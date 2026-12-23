import ConLecheX86.Hand.F2.Model2.CopyR
import ConLecheX86.F2.Prove.F7.DefeqArms
import ConLecheX86.F2.Prove.F7.KCallF
import ConLecheX86.F2.Prove.F7.OffCycle
import ConLecheX86.Hand.Prove.F10.UnfoldWhnfHC

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Model.M3c ConLecheX86.Prove.Store
open_if_ns ConLecheX86.Prove.F7
open_if_ns ConLecheX86.F2.Prove.Store ConLecheX86.F2.Prove.F7
open ConLeche

namespace ConLecheX86.F2.Prove.F7.Loop
open_if_ns ConLecheX86.Prove
open_if_ns ConLecheX86.Prove.F7.Arm
open_if_ns ConLecheX86.F2.Prove.F7.Arm

/-- The model of an unfolding with a limit, per flag, level record and environment view: depth, limit, the side; the answer and the unfoldings behind the
first. -/
abbrev UnfoldM := Bool → KnotH → EnvV → Nat → Option Nat → H → RM (Option (H × Nat))

/-- The limit's word: the rank, or all ones. -/
def limW : Option Nat → BitVec 64
  | some r => if r < 2 ^ 64 then BitVec.ofNat 64 r else BitVec.allOnes 64
  | none => BitVec.allOnes 64

/-- The arguments of the unfolding: the side, the depth, the limit. -/
structure HDL where
  i : Handle
  d : Nat
  lim : Option Nat

/-- The registers of `HDL`; the side is a live expression node. -/
def HDL.regs (σ : RState) (x : HDL) (t : MachineData) : Prop :=
  t.regs.rdi.toBitVec.toNat = x.i ∧ t.regs.rdx.toBitVec.toNat = x.d ∧ t.regs.r10.toBitVec = limW x.lim ∧ LiveE σ.store x.i

/-- The answer of the unfolding: 0, or the handle; the number is in no register. -/
def resUW (v : Option (H × Nat)) (σ' : RState) (s : MachineData) : Prop :=
  ConLecheX86.Prove.F7.resOH (v.map Prod.fst) σ' s

/-- The unfoldings behind the first. -/
def costUW (v : Option (H × Nat)) : Nat := (v.map Prod.snd).getD 0

section Contracts

variable [XHost] (V : KView) (K : EnvV → Nat → Bool → KnotH)

/-- **The contract form with a cost**: `rmCF`, and the answer's cost is paid from `S_FUEL`. -/
def rmCJ {α β : Type} (sig : ConLecheX86.Prove.F7.KSig α β) (xf : α → EnvV → RState → Prop) (cost : β → Nat) (m : α → EnvV → Bool → RM β) (n : Nat) :
    Contract (KArgs V α) :=
  { rmC V sig m n with
    args := fun a t => (rmC V sig m n).args a t ∧ xf a.a a.fe a.σ
    post := fun a t s => ∃∗ v : β, ∃∗ σ' : RState, ∃∗ x' : KImg V, ∃∗ φ' : Nat,
      ⌜m a.a a.fe a.e a.σ = .ok (v, σ') ∧ sig.res v σ' s ∧ KRep V a.fe x' σ' ∧ KGeom V a.x x' ∧
        a.σ.store.Ext σ'.store ∧ φ' + cost v ≤ a.φ ∧ KPadsKept a.σ.store σ'.store a.x.img x'.img⌝ ∗
      (KCells V a.S a.B x' ∗ ConLecheX86.Prove.F7.KnotWords a.S a.lim φ' a.e ∗ sig.xcells a.a ∗
        memRegion a.lo (t.regs.rsp.toBitVec.toNat - a.lo.toNat)) }

/-- **The call rule of `rmCJ`**: `wpS_callKF`'s, and the answer's cost with the new fuel is at most the old fuel. -/
theorem wpS_callKJ {aw : Width} {tgt : RelRegOrMem} {rest : Program} {Q : MachineData → Prop}
    {E : Int64 → MachineData → Prop} {s : MachineData} {P F : SepProp} {f : Int64}
    {β γ : Type} {sig : KSig β γ} {cost : γ → Nat} {xf : β → EnvV → RState → Prop}
    {m : β → EnvV → Bool → RM γ} {n : Nat}
    (htgt : ∀ mm, SepProp.Satisfies P mm → ∀ pr, @TargetIs _ (.mk aw) tgt { s with dmem := mm } pr f.toBitVec)
    (hc : (rmCJ V sig xf cost m n).Meets 0 f) (y : KArgs V β)
    (hmem : P ⊢ KAt V y y.x y.φ (sig.xcells y.a) s.regs.rsp.toBitVec F)
    (h14 : s.regs.r14.toBitVec = y.S) (h15 : s.regs.r15.toBitVec = y.B)
    (hregs : sig.regs y.σ y.a (callEntry s 0).noMem) (hxf : xf y.a y.fe y.σ)
    (hrep : KRep V y.fe y.x y.σ) (hn : y.φ ≤ n) (htop : y.φ ≤ fuelTop)
    (hlo : y.lo.toNat + cStackSlack ≤ y.lim.toNat)
    (hneed : y.lo.toNat + sig.need + 8 ≤ s.regs.rsp.toBitVec.toNat)
    (hacc : KAcc V y.S y.B y.x) (hxacc : sig.xacc y.a) (harea : StackArea y.lo (s.regs.rsp.toBitVec - 8#64))
    (hal : s.regs.rsp.toBitVec.toNat % 16 = 0) (hdf : s.df = false)
    (hret : ∀ (s' : MachineData) (v : γ) (σ' : RState) (x' : KImg V) (φ' : Nat),
      m y.a y.fe y.e y.σ = .ok (v, σ') → sig.res v σ' (afterCall s s').noMem → KRep V y.fe x' σ' →
      KGeom V y.x x' → y.σ.store.Ext σ'.store → φ' ≤ y.φ → φ' + cost v ≤ y.φ → ConLecheX86.F2.Prove.F7.KPadsKept y.σ.store σ'.store y.x.img x'.img →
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
      ((KCells V y.S y.B y.x ∗ KnotWords y.S y.lim y.φ y.e ∗ sig.xcells y.a ∗
        memRegion y.lo ((s.regs.rsp.toBitVec - 8#64).toNat - y.lo.toNat)) ∗ F)
    simp only [KAt]
    rw [hsplit]
    xent
  ·
    refine ⟨⟨?_, ?_, hregs, hrep, hn, htop, hlo, ?_⟩, hxf⟩
    · rw [ConLecheX86.Prove.F7.callEntry_r14]; exact h14
    · rw [ConLecheX86.Prove.F7.callEntry_r15]; exact h15
    · rw [hsp, hsub]; omega
  ·
    intro s' _
    intro mm hmm
    obtain ⟨hh, hh1, hh2⟩ := hmm
    simp only [rmCJ, sepExists_sepConj_left, sepExists_sepConj_right] at hh1
    obtain ⟨v, σ', x', φ', hh1⟩ := hh1
    dsimp only at hh1
    rw [sepConj_assoc (⌜_⌝), sepConj_pure_left_comm, pure_sepConj] at hh1
    obtain ⟨⟨hm, hres, hrep', hgeom, hext, hφ, hext_pk⟩, hh1⟩ := hh1
    refine hret s' v σ' x' φ' hm hres hrep' hgeom hext (by omega) hφ hext_pk mm ⟨hh, ?_, hh2⟩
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

/-- **`unfold_whnf_c` with a limit, at rank `n`**, at the entries where the head of `e` is unfoldable; `nu`: the bytes below `rsp` that the routine and its
calls before a room test use. -/
def uwlC (UW : UnfoldM) (n nu : Nat) : Contract (KArgs V HDL) :=
  rmCJ V { regs := HDL.regs, res := resUW, need := nu } (fun x fe σ => M3c.unfoldableHeadH fe x.i σ = .ok (true, σ)) costUW
    (fun x fe e => UW e (K fe n e) fe x.d x.lim x.i) n

/-- The form of `lazyLC` without its condition on `S_FUEL`. -/
def lazyLC0 (UW : UnfoldM) (n : Nat) : Contract (KArgs V HHD) :=
  rmC V { regs := fun σ x t => HHD.regs σ x t ∧ HeadZ σ x.a t.regs.rcx.toBitVec ∧ HeadZ σ x.b t.regs.r8.toBitVec, res := resLazyH }
    (fun x fe e => lazyLoopHF2 e (K fe n e) fe (UW e (K fe n e) fe) (codedH fe) x.d defeqLoopFuel x.a x.b) n

/-- **`lazy_delta`** over the unfolding `UW`; a unit of `S_FUEL` has been taken before the call. -/
def lazyLC (UW : UnfoldM) (n : Nat) : Contract (KArgs V HHD) :=
  { lazyLC0 V K UW n with args := fun a t => (lazyLC0 V K UW n).args a t ∧ a.φ < ConLecheX86.Prove.F7.fuelTop }

/-- The outcomes of `lazyLC` are `lazyLC0`'s. -/
theorem lazyLC.outcome {UW : UnfoldM} {n d : Nat} {a : KArgs V HHD} {F : SepProp} {ra : Int64} {t : MachineData} {st : MachineState} :
    (lazyLC V K UW n).Outcome d a F ra t st = (lazyLC0 V K UW n).Outcome d a F ra t st := rfl

/-- **A give-up** of `lazy_delta`. -/
theorem lazyLC.out_end (UW : UnfoldM) {n : Nat} {a : KArgs V HHD} {F : SepProp} {ra : Int64} {t st : MachineData} {pc : Int64}
    (ha : ConLecheX86.Prove.Exit.GiveUp pc) (h14 : st.regs.r14 = t.regs.r14) (h15 : st.regs.r15 = t.regs.r15)
    (hdf : st.df = false) (hkept : Kept t st) (hm : st.dmem ⊨ anyHeap ∗ F) : (lazyLC V K UW n).Outcome 0 a F ra t ⟨st, pc⟩ :=
  Or.inr ⟨⟨ha, h14, h15, hdf, hkept⟩, hm⟩

/-- **A callee's give-up is `lazy_delta`'s.** -/
theorem lazyLC.out_end_of (UW : UnfoldM) {n : Nat} {a : KArgs V HHD} {F : SepProp} {ra : Int64} {t t' st : MachineData} {pc : Int64}
    (h : ConLecheX86.Prove.Exit.GiveUpAt t' pc st) (h14 : t'.regs.r14 = t.regs.r14) (h15 : t'.regs.r15 = t.regs.r15) (hk : Kept t t')
    (hm : st.dmem ⊨ anyHeap ∗ F) : (lazyLC V K UW n).Outcome 0 a F ra t ⟨st, pc⟩ :=
  Or.inr ⟨ConLecheX86.Prove.Exit.GiveUpAt.trans h h14 h15 hk, hm⟩

/-- **`lazy_delta_step`** over the unfolding `UW`. -/
def stepUC (UW : UnfoldM) (n : Nat) : Contract (KArgs V HHD) :=
  rmC V { regs := HHD.regs, res := ConLecheX86.Prove.F7.Arm.resStep } (fun x fe e => lazyDeltaStepUHF2 e (K fe n e) fe (UW e (K fe n e) fe) x.d x.a x.b) n

/-- **`lazy_delta_proj`** over the unfolding `UW`: models' generic `lazyDeltaProjReductionGH` at the step `lazyDeltaStepUH`, with the loop's rounds. -/
def projUC (UW : UnfoldM) (n : Nat) : Contract (KArgs V ConLecheX86.Prove.F7.Arm.PArgs) :=
  rmC V { regs := ConLecheX86.Prove.F7.Arm.PArgs.regs, res := resB }
    (fun x fe e => lazyDeltaProjReductionGHF2 (K fe n e) fe (lazyDeltaStepUHF2 e (K fe n e) fe (UW e (K fe n e) fe)) x.d x.sn x.i defeqLoopFuel x.a x.b) n

/-- **`defeq_proj_pair`** over the unfolding `UW`: models' generic `defeqProjPairGH` at the step `lazyDeltaStepUH`. -/
def pairUC (UW : UnfoldM) (n : Nat) : Contract (KArgs V HHD) :=
  rmC V { regs := HHD.regs, res := resB }
    (fun x fe e => defeqProjPairGHF2 (K fe n e) fe (lazyDeltaStepUHF2 e (K fe n e) fe (UW e (K fe n e) fe)) x.d x.a x.b) n

/-- The arguments of `reduce_nat2`: the constant, the two arguments, the depth. -/
structure NatTwo where
  c : Handle
  a : Handle
  b : Handle
  d : Nat

/-- The registers of `NatTwo`: three live nodes. -/
def NatTwo.regs (σ : RState) (x : NatTwo) (t : MachineData) : Prop :=
  t.regs.rdi.toBitVec.toNat = x.c ∧ t.regs.rsi.toBitVec.toNat = x.a ∧ t.regs.rdx.toBitVec.toNat = x.b ∧ t.regs.rcx.toBitVec.toNat = x.d ∧
    LiveE σ.store x.c ∧ LiveE σ.store x.a ∧ LiveE σ.store x.b

/-- **`reduce_nat2`**: the constant's name is that of a binary operation with a number of `natBinOpOfH?`. -/
def natTwoC (nr n : Nat) : Contract (KArgs V NatTwo) :=
  let c := rmC V { regs := NatTwo.regs, res := ConLecheX86.Prove.F7.resOH, need := nr } (fun x fe e => ConLecheX86.Link.Head.natTwoHF2 (K fe n e) fe x.d x.c x.a x.b) n
  { c with args := fun a t => c.args a t ∧ ∃ nm us, a.σ.store.viewE? a.a.c = some (.const nm us) ∧ (natBinOpOfH? a.fe nm).isSome }

end Contracts

end ConLecheX86.F2.Prove.F7.Loop
