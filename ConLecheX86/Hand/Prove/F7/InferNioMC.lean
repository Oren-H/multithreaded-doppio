import ConLecheX86.F2.Prove.F7.KCall
import ConLecheX86.F2.Prove.F7.Infer.Entry
import ConLecheX86.F2.Prove.Kept.TypeGet
import ConLecheX86.F2.Gen.OpenIf

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Prove.Store ConLeche
open_if_ns ConLecheX86.F2.Prove.Store

namespace ConLecheX86.F2.Prove.F7.Infer.Entry
open_if_ns ConLecheX86.Prove.F7.Infer.Entry
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F7 ConLecheX86.Prove.F7.Infer

open_if_ns ConLecheX86.F2.Prove.F7 ConLecheX86.F2.Prove.F7.Infer

variable [XHost] {L : Lim2} (V : KView) (K : EnvV → Nat → Bool → KnotH)

/-- T1's facts at the ghost `a` and the frame `Fr` with the stack area up to `r` (`T1Facts` with `r` for the
entry's stack pointer): the knot's cells, its words (`S_FUEL` one below `y.φ`, tower `false`) and the area
`[y.lo, r)` are `kr_type_get`'s cells of `a` beside `Fr`, with the facts the inline read of T1 stands on. -/
def _root_.ConLecheX86.Hand.Prove.F7.InferNioM.T1At (probeT : EnvV → Bool → Handle → RM (Option Handle))
    (y : KArgs V HFD) (r : BitVec 64) (a : ConLecheX86.F2.Prove.Kept.TypeGet.Args) (Fr : SepProp) : Prop :=
  (KCells V y.S y.B y.x ∗ KnotWords y.S y.lim (y.φ - 1) false ∗ memRegion y.lo (r.toNat - y.lo.toNat)) =
    (ConLecheX86.F2.Prove.Kept.TypeGet.Cells y.S y.B a ∗ Fr) ∧
  a.h = y.a.i ∧ a.e = false ∧ y.a.f = false ∧ y.e = false ∧ y.a.i + 2 < a.us.length ∧
  (ConLecheX86.F2.Prove.Kept.smallU a.us y.a.i = false → y.a.i + 5 < a.us.length) ∧ a.us.length ≤ 2 ^ 32 ∧
  SideOK a.t1 ∧ a.n < 2 ^ 64 ∧ RdOK y.B (4 * a.us.length) ∧ RdOK a.t1.base (8 * a.t1.slots.length) ∧
  (ConLecheX86.F2.Prove.Kept.TypeGet.plain a ≠ 0 →
    probeT y.fe false y.a.i y.σ = .ok (some (ConLecheX86.F2.Prove.Kept.TypeGet.plain a), y.σ) ∧
    LiveE y.σ.store (ConLecheX86.F2.Prove.Kept.TypeGet.plain a)) ∧
  (ConLecheX86.F2.Prove.Kept.TypeGet.plain a = 0 → a.n = 0 → probeT y.fe false y.a.i y.σ = .ok (none, y.σ))

open ConLecheX86.Hand.Prove.F7.InferNioM

theorem _root_.ConLecheX86.Hand.Prove.F7.InferNioM.t1Facts_iff (probeT : EnvV → Bool → Handle → RM (Option Handle))
    (y : KArgs V HFD) (t : MachineData) (a : ConLecheX86.F2.Prove.Kept.TypeGet.Args) (Fr : SepProp) :
    T1Facts V probeT y t a Fr ↔ T1At V probeT y t.regs.rsp.toBitVec a Fr :=
  Iff.rfl

/-- **`rmC` after a fuel step of the caller**: the fuel word one below the ghost's `φ` at the entry, `1 ≤ φ` and a
further fact `X` of the entry; `rmC`'s post, give-up and access facts. -/
def _root_.ConLecheX86.Hand.Prove.F7.InferNioM.rmCS {α β : Type} (sig : ConLecheX86.Prove.F7.KSig α β)
    (m : α → EnvV → Bool → RM β) (n : Nat) (X : KArgs V α → MachineData → Prop) : Contract (KArgs V α) where
  pre a t := KCells V a.S a.B a.x ∗ KnotWords a.S a.lim (a.φ - 1) a.e ∗ sig.xcells a.a ∗
    memRegion a.lo (t.regs.rsp.toBitVec.toNat - a.lo.toNat)
  args a t := (rmC V sig m n).args a t ∧ 1 ≤ a.φ ∧ X a t
  post := (rmC V sig m n).post
  ends := (rmC V sig m n).ends
  acc := (rmC V sig m n).acc

/-- **`infer_nio_m` at rank `n`**: `rmCS` at `inferNioC`'s registers and model, with T1's facts at a ghost whose
plain read is `0`. -/
def _root_.ConLecheX86.Hand.Prove.F7.InferNioM.inferNioMC (probeT : EnvV → Bool → Handle → RM (Option Handle)) (n : Nat) :
    Contract (KArgs V HFD) :=
  rmCS V { regs := nioRegs, res := resH }
    (fun x fe e => if x.f then (K fe n e).inferIO x.d x.i else (K fe n e).infer x.d x.i) n
    (fun a t => ∃ (ga : ConLecheX86.F2.Prove.Kept.TypeGet.Args) (Fr : SepProp),
      T1At V probeT a t.regs.rsp.toBitVec ga Fr ∧ ConLecheX86.F2.Prove.Kept.TypeGet.plain ga = 0)

/-- **The call rule of `rmCS`** (`wpS_callK` with the fuel word one below the ghost's `φ`, `1 ≤ φ` and the entry's
fact `X`). -/
theorem _root_.ConLecheX86.Hand.Prove.F7.InferNioM.wpS_callS {aw : Width} {tgt : RelRegOrMem} {rest : Program}
    {Q : MachineData → Prop} {E : Int64 → MachineData → Prop} {s : MachineData} {P F : SepProp} {f : Int64}
    {β γ : Type} {sig : ConLecheX86.Prove.F7.KSig β γ} {m : β → EnvV → Bool → RM γ} {n : Nat}
    {X : KArgs V β → MachineData → Prop}
    (htgt : ∀ mm, SepProp.Satisfies P mm → ∀ pr, @TargetIs _ (.mk aw) tgt { s with dmem := mm } pr f.toBitVec)
    (hc : (rmCS V sig m n X).Meets 0 f) (y : KArgs V β)
    (hmem : P ⊢ KAt V y y.x (y.φ - 1) (sig.xcells y.a) s.regs.rsp.toBitVec F)
    (h14 : s.regs.r14.toBitVec = y.S) (h15 : s.regs.r15.toBitVec = y.B)
    (hregs : sig.regs y.σ y.a (callEntry s 0).noMem)
    (hrep : KRep V y.fe y.x y.σ) (hn : y.φ ≤ n) (htop : y.φ ≤ ConLecheX86.Prove.F7.fuelTop)
    (hlo : y.lo.toNat + ConLecheX86.Prove.F7.cStackSlack ≤ y.lim.toNat)
    (hneed : y.lo.toNat + sig.need + 8 ≤ s.regs.rsp.toBitVec.toNat)
    (hφ : 1 ≤ y.φ) (hX : X y (callEntry s 0).noMem)
    (hacc : KAcc V y.S y.B y.x) (hxacc : sig.xacc y.a) (harea : StackArea y.lo (s.regs.rsp.toBitVec - 8#64))
    (hal : s.regs.rsp.toBitVec.toNat % 16 = 0) (hdf : s.df = false)
    (hret : ∀ (s' : MachineData) (v : γ) (σ' : RState) (x' : KImg V) (φ' : Nat),
      m y.a y.fe y.e y.σ = .ok (v, σ') → sig.res v σ' (afterCall s s').noMem → KRep V y.fe x' σ' →
      KGeom V y.x x' → y.σ.store.Ext σ'.store → φ' ≤ y.φ → KPadsKept y.σ.store σ'.store y.x.img x'.img →
      wpS rest Q E (afterCall s s')
        (SepProp.Satisfies (KAt V y x' φ' (sig.xcells y.a) s.regs.rsp.toBitVec F)))
    (hend : ∀ (ra a' : Int64) (s' : MachineData),
      ConLecheX86.Prove.Exit.GiveUpAt (callEntry s ra).noMem a' s'.noMem →
      (s'.dmem ⊨ SepProp.anyHeap ∗ F) → E a' s') :
    wpS (.instr (.regular aw .W64 (.call tgt)) :: rest) Q E s (SepProp.Satisfies P) := by
  have hsp := ConLecheX86.Prove.F7.callEntry_rsp s 0
  have hrl := s.regs.rsp.toBitVec.isLt
  have hsub : (s.regs.rsp.toBitVec - 8#64).toNat = s.regs.rsp.toBitVec.toNat - 8 := by
    simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; omega
  have hsplit : memRegion y.lo (s.regs.rsp.toBitVec.toNat - y.lo.toNat) =
      memRegion (s.regs.rsp.toBitVec - 8#64) 8 ∗
        memRegion y.lo ((s.regs.rsp.toBitVec - 8#64).toNat - y.lo.toNat) := by
    rw [memRegion_split_below (n := 8) (by omega), hsub]
  refine wpS_callR' htgt hc (x := y) (F := F) (D := 8) (by omega) (by decide) ?_ hal hdf ?_ ?_ ?_ ?_ ?_
  ·
    refine SepProp.entails_trans hmem ?_
    show _ ⊢ memRegion (s.regs.rsp.toBitVec - BitVec.ofNat 64 8) 8 ∗
      ((KCells V y.S y.B y.x ∗ KnotWords y.S y.lim (y.φ - 1) y.e ∗ sig.xcells y.a ∗
        memRegion y.lo ((s.regs.rsp.toBitVec - 8#64).toNat - y.lo.toNat)) ∗ F)
    simp only [KAt]
    rw [hsplit]
    xent
  ·
    refine ⟨⟨?_, ?_, hregs, hrep, hn, htop, hlo, ?_⟩, hφ, hX⟩
    · rw [ConLecheX86.Prove.F7.callEntry_r14]; exact h14
    · rw [ConLecheX86.Prove.F7.callEntry_r15]; exact h15
    · rw [hsp, hsub]; omega
  ·
    intro s' _
    intro mm hmm
    obtain ⟨hh, hh1, hh2⟩ := hmm
    simp only [rmCS, rmC, sepExists_sepConj_left, sepExists_sepConj_right] at hh1
    obtain ⟨v, σ', x', φ', hh1⟩ := hh1
    dsimp only at hh1
    rw [sepConj_assoc (⌜_⌝), sepConj_pure_left_comm, pure_sepConj] at hh1
    obtain ⟨⟨hm, hres, hrep', hgeom, hext, hφ', hpads⟩, hh1⟩ := hh1
    refine hret s' v σ' x' φ' hm hres hrep' hgeom hext hφ' hpads mm ⟨hh, ?_, hh2⟩
    have e : (callEntry s 0).regs.rsp.toBitVec = s.regs.rsp.toBitVec - 8#64 := hsp
    rw [e] at hh1
    refine (show _ ⊢ _ from ?_) hh hh1
    simp only [KAt, Reg64s.get64]
    rw [hsplit]
    xent
  ·
    intro ra a' s' hg hm'
    exact hend ra a' s' hg hm'
  ·
    refine ⟨hacc, hxacc, ?_⟩
    rw [hsp]; exact harea
  ·
    show StackAt 0 (s.regs.rsp.toBitVec - 8#64)
    exact StackArea.guard (slack := 0) harea (by have := harea.1; omega)

end ConLecheX86.F2.Prove.F7.Infer.Entry
