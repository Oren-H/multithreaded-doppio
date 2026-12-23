import ConLecheX86.F2.Prove.F7.KCall
import ConLecheX86.F2.Prove.F7.KFacts
import ConLecheX86.Compose.Bridge.WscopedKnot
import ConLecheX86.F2.Prove.Env.Base
import ConLecheX86.F2.Prove.Env.Step
import ConLecheX86.F2.Prove.Env.View
import ConLecheX86.F2.Prove.F7.EnvKView
import ConLecheX86.F2.Prove.F7.Knot
import ConLecheX86.F2.Prove.Kept.ModelRel
import ConLecheX86.F2.Prove.Store.MakersVC
import ConLecheX86.F2.Prove.View.Whole
import ConLecheX86.F2.Gen.OpenIf

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech SepProp
open X86WP (XHost XInfixAt)
open ConLeche ConLecheX86.Model ConLecheX86.Prove.Store
open_if_ns ConLecheX86.F2.Prove.Store

namespace ConLecheX86.F2.Prove.F7.M2c.CallWscoped
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F7 ConLecheX86.Prove.F7.M2c

open_if_ns ConLecheX86.F2.Prove.F7
open ConLecheX86.Compose.Bridge.WscopedKnot (WsK wsSig wscopedH)

variable [XHost]

/-- **`wscoped` in the knot form at a view `V`**: `rmC` with the signature
`wsSig` (registers `rdi d`, `rsi e` with `e` decoding, a `Bool` answer, need 16) and the model `wscopedH d e`. -/
abbrev wsK (V : KView) : Contract (KArgs V WsK) :=
  rmC V wsSig (fun x _ _ => wscopedH x.d x.e) fuelTop

omit [XHost] in
/-- The model `wscopedH` only reads the store. -/
theorem wscopedH_inv {d e : Nat} {σ σ' : RState} {b : Bool} (h : wscopedH d e σ = .ok (b, σ')) :
    wscopedBW σ.store d e = some b ∧ σ' = σ := by
  cases hv : wscopedBW σ.store d e with
  | none =>
    simp [wscopedH, Red.readS, hv, bind, StateT.bind, get, getThe, MonadStateOf.get, StateT.get, Pure.pure,
      Except.pure, Except.bind] at h
    first
    | (cases h; done)
    | (simp [throw, throwThe, MonadExceptOf.throw, StateT.lift, Except.bind, bind] at h; done)
  | some b' =>
    have h' := ConLecheX86.Compose.Bridge.WscopedKnot.wscopedH_run (σ := σ) hv
    rw [h'] at h
    cases h
    exact ⟨rfl, rfl⟩

omit [XHost] in
theorem callEntry_rdi_rsi (s : MachineData) (ra : Int64) :
    (callEntry s ra).noMem.regs.rdi = s.regs.rdi ∧ (callEntry s ra).noMem.regs.rsi = s.regs.rsi := by
  simp [callEntry, Reg64s.get64, Reg64s.set64]

/-- **THE `wscoped` CALL STEP in the knot form** (call 13 of `major_to_ctor`, `wscoped(rdi d, esi fab)`), at any view
`V`, from `wscoped`'s knot form `wsK V`: the answer `wscopedBW σ.store d fab` in `eax`; afterwards an image `x'` with
`KRep` at the same model state, `KGeom x x'` and the fuel `φ' ≤ φ`; `xc` and `F` unchanged. -/
theorem wpS_callWscopedK (V : KView) {aw : Width} {tgt : RelRegOrMem} {rest : Program} {Q : MachineData → Prop}
    {E : Int64 → MachineData → Prop} {s : MachineData} {P F : SepProp} {f : Int64} {β : Type}
    (htgt : ∀ mm, SepProp.Satisfies P mm → ∀ pr, @TargetIs _ (.mk aw) tgt { s with dmem := mm } pr f.toBitVec)
    (hc : (wsK V).Meets 0 f)
    (y : KArgs V β) (x : KImg V) (σ : RState) (φ : Nat) (xc : SepProp) (d fab : Nat)
    (hmem : P ⊢ KAt V y x φ xc s.regs.rsp.toBitVec F)
    (h14 : s.regs.r14.toBitVec = y.S) (h15 : s.regs.r15.toBitVec = y.B)
    (hrdi : s.regs.rdi.toBitVec.toNat = d) (hrsi : s.regs.rsi.toBitVec.toNat = fab) (hfab : LiveE σ.store fab)
    (hrep : KRep V y.fe x σ) (hacc : KAcc V y.S y.B x) (htop : φ ≤ fuelTop)
    (hlo : y.lo.toNat + cStackSlack ≤ y.lim.toNat)
    (harea : StackArea y.lo (s.regs.rsp.toBitVec - 8#64)) (hlo24 : y.lo.toNat + 24 ≤ s.regs.rsp.toBitVec.toNat)
    (hal : s.regs.rsp.toBitVec.toNat % 16 = 0) (hdf : s.df = false)
    (hret : ∀ (s' : MachineData) (b : Bool) (x' : KImg V) (φ' : Nat),
      wscopedBW σ.store d fab = some b → (afterCall s s').regs.rax.toBitVec.toNat = b.toNat →
      KRep V y.fe x' σ → KGeom V x x' → φ' ≤ φ →
      ConLecheX86.F2.Prove.F7.KPadsKept σ.store σ.store x.img x'.img →
      wpS rest Q E (afterCall s s') (SepProp.Satisfies (KAt V y x' φ' xc s.regs.rsp.toBitVec F)))
    (hend : ∀ (ra a' : Int64) (s' : MachineData),
      ConLecheX86.Prove.Exit.GiveUpAt (callEntry s ra).noMem a' s'.noMem →
      (s'.dmem ⊨ SepProp.anyHeap ∗ F) → E a' s') :
    wpS (.instr (.regular aw .W64 (.call tgt)) :: rest) Q E s (SepProp.Satisfies P) := by
  obtain ⟨e1, e2⟩ := callEntry_rdi_rsi s 0
  refine wpS_callK V htgt hc (⟨y.S, y.B, y.fe, x, σ, φ, y.e, y.lo, y.lim, ⟨d, fab⟩⟩ : KArgs V WsK) (F := xc ∗ F)
    ?_ h14 h15 ?_ hrep htop htop hlo ?_ hacc trivial harea hal hdf ?_ ?_
  ·
    refine SepProp.entails_trans hmem ?_
    simp only [KAt, wsSig]
    xent
  ·
    refine ⟨?_, ?_, ?_⟩
    · show (callEntry s 0).noMem.regs.rdi.toBitVec.toNat = d
      rw [e1]; exact hrdi
    · show (callEntry s 0).noMem.regs.rsi.toBitVec.toNat = fab
      rw [e2]; exact hrsi
    · obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp (show (σ.store.viewE? fab).isSome = true from hfab)
      exact ConLecheX86.Link.decodeE_isSome_of_view hrep.1.wf hv
  ·
    show y.lo.toNat + 16 + 8 ≤ s.regs.rsp.toBitVec.toNat
    omega
  ·
    intro s' v σ' x' φ' hm hres hrep' hgeom _hext hφ hpk
    obtain ⟨hb, rfl⟩ := wscopedH_inv hm
    intro mm hmm
    obtain ⟨hh, hh1, hh2⟩ := hmm
    refine hret s' v x' φ' hb hres hrep' hgeom hφ hpk mm ⟨hh, ?_, hh2⟩
    refine (show _ ⊢ _ from ?_) hh hh1
    simp only [KAt, wsSig]
    xent
  ·
    intro ra a' s' hg hm'
    exact hend ra a' s' hg (any_absorb hm')

/-! ## At the whole view -/

end ConLecheX86.F2.Prove.F7.M2c.CallWscoped
