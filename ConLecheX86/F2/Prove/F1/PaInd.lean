import ConLecheX86.F2.Prove.F1.PaIndC
import ConLecheX86.F2.Prove.F1.PiValidate
import ConLecheX86.Prove.F1.PaIndC
import ConLecheX86.Prove.F1.PaIndBuildFacts
import ConLecheX86.Prove.F1.MixedVal

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open ConLeche ConLeche.Frontend ConLecheX86.Model ConLecheX86.Model.Parse ConLecheX86.Model.Renum ConLecheX86.Prove.Store
  ConLecheX86.Prove.F1.Decl ConLecheX86.Prove.Exit

namespace ConLecheX86.F2.Prove.F1.PaInd

open ConLecheX86.Prove.F1.PaInd (D)

open ConLecheX86.Prove.F1 ConLecheX86.Prove.F1.Apply

/-- `pa_ind:` (19 instructions). -/
def code : Program := ⸨prog|
pa_ind:
  pushq %rbx
  movq %rdi, %rbx
  movq 16(%rbx), %rdi
  movq 24(%rbx), %rsi
  callq pv_unsafe
  movq 16(%rbx), %rdi
  movq 24(%rbx), %rsi
  callq pv_flags
  movq 16(%rbx), %rdi
  movq 24(%rbx), %rsi
  callq pv_nparams
  movq %rbx, %rdi
  callq pa_ind_res
  movq %rbx, %rdi
  callq pi_validate
  movq %rbx, %rdi
  callq pa_ind_build
  popq %rbx
  retq⸩

variable [XHost]

inductive Cut | entry

def cuts (x : Args) (R : SepProp) (ra : Int64) (t : MachineData) : Cuts Cut where
  lab | .entry => "pa_ind"
  pre
    | .entry => fun s => s.regs.rsp = t.regs.rsp ∧ Kraken.X64.SysV.SavedRegs t s ∧ s.df = false ∧ Kept t s ∧
        s.regs.rsp.toBitVec.toNat % 16 = 8 ∧ s.regs.rdi = t.regs.rdi ∧ indC.args x s ∧ indC.acc x s ∧
        StackAt 112 s.regs.rsp.toBitVec
  mem
    | .entry => fun s => SepProp.Satisfies ((s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗
        memRegion (s.regs.rsp.toBitVec - BitVec.ofNat 64 112) 112 ∗ (indC.pre x t.noMem ∗ R))
  meas
    | .entry => fun _ => 0

/-! ## The callees' ghost records -/

/-- `pi_validate`'s ghost record: LREC at `lr`, the state block `S`, the words `pa_ind_res` left. -/
noncomputable def pvx (x : Args) (lr S : BitVec 64) : ConLecheX86.F2.Prove.F1.PiValidate.Args :=
  { lr := lr, LR := x.LR, S := S, ob := x.ob, OW := x.OW, ib := x.ib,
    IW := PaIndRes.IWs (rx x) x.tys.length x.cts.length x.rcs.length, o := x.o, oc := x.oc, or := x.or,
    lb := x.lb, LW := PaIndRes.LWs (rx x) x.tys.length x.rcs.length, B := x.B, us := x.us, p := x.p,
    tys := PaIndRes.mT (rx x), cts := PaIndRes.mC (rx x), rcs := PaIndRes.mR (rx x) }

/-- `pa_ind_build`'s ghost record: the words after `pa_ind_res`, ORD after `pi_validate`, its `ordered`. -/
noncomputable def bx (x : Args) (lr S : BitVec 64) (ord : List (IndCtorRec × Handle)) : PaIndBuild.Args :=
  { p := x.p, m := x.m, d := x.d, ds := x.ds, LR := x.LR, ib := x.ib,
    IW := PaIndRes.IWs (rx x) x.tys.length x.cts.length x.rcs.length, o := x.o, oc := x.oc, oR := x.or,
    lb := x.lb, LW := PaIndRes.LWs (rx x) x.tys.length x.rcs.length, ub := x.rb,
    UW := PaIndRes.RWs (rx x) x.rcs.length 0, ob := x.ob, OW := ConLecheX86.F2.Prove.F1.PiValidate.finalOrd (pvx x lr S),
    tys := PaIndRes.mT (rx x), cts := PaIndRes.mC (rx x), rcs := PaIndRes.mR (rx x), ord := ord, w := x.ren.names.word }

/-! ## The ghost records' fields (rewritten one by one; the records stay folded where they are arguments) -/

omit [XHost] in
theorem rx_p (x : Args) : (rx x).p = x.p := rfl
omit [XHost] in
theorem rx_m (x : Args) : (rx x).m = x.m := rfl
omit [XHost] in
theorem rx_LR (x : Args) : (rx x).LR = x.LR := rfl
omit [XHost] in
theorem rx_ib (x : Args) : (rx x).ib = x.ib := rfl
omit [XHost] in
theorem rx_IW (x : Args) : (rx x).IW = x.IW := rfl
omit [XHost] in
theorem rx_o (x : Args) : (rx x).o = x.o := rfl
omit [XHost] in
theorem rx_oc (x : Args) : (rx x).oc = x.oc := rfl
omit [XHost] in
theorem rx_or (x : Args) : (rx x).or = x.or := rfl
omit [XHost] in
theorem rx_lb (x : Args) : (rx x).lb = x.lb := rfl
omit [XHost] in
theorem rx_LW (x : Args) : (rx x).LW = x.LW := rfl
omit [XHost] in
theorem rx_rb (x : Args) : (rx x).rb = x.rb := rfl
omit [XHost] in
theorem rx_RW (x : Args) : (rx x).RW = x.RW := rfl
omit [XHost] in
theorem rx_tys (x : Args) : (rx x).tys = x.tys := rfl
omit [XHost] in
theorem rx_cts (x : Args) : (rx x).cts = x.cts := rfl
omit [XHost] in
theorem rx_rcs (x : Args) : (rx x).rcs = x.rcs := rfl
omit [XHost] in
theorem pvx_lr (x : Args) (lr S : BitVec 64) : (pvx x lr S).lr = lr := rfl
omit [XHost] in
theorem pvx_LR (x : Args) (lr S : BitVec 64) : (pvx x lr S).LR = x.LR := rfl
omit [XHost] in
theorem pvx_S (x : Args) (lr S : BitVec 64) : (pvx x lr S).S = S := rfl
omit [XHost] in
theorem pvx_ob (x : Args) (lr S : BitVec 64) : (pvx x lr S).ob = x.ob := rfl
omit [XHost] in
theorem pvx_OW (x : Args) (lr S : BitVec 64) : (pvx x lr S).OW = x.OW := rfl
omit [XHost] in
theorem pvx_ib (x : Args) (lr S : BitVec 64) : (pvx x lr S).ib = x.ib := rfl
omit [XHost] in
theorem pvx_o (x : Args) (lr S : BitVec 64) : (pvx x lr S).o = x.o := rfl
omit [XHost] in
theorem pvx_oc (x : Args) (lr S : BitVec 64) : (pvx x lr S).oc = x.oc := rfl
omit [XHost] in
theorem pvx_or (x : Args) (lr S : BitVec 64) : (pvx x lr S).or = x.or := rfl
omit [XHost] in
theorem pvx_lb (x : Args) (lr S : BitVec 64) : (pvx x lr S).lb = x.lb := rfl
omit [XHost] in
theorem pvx_B (x : Args) (lr S : BitVec 64) : (pvx x lr S).B = x.B := rfl
omit [XHost] in
theorem pvx_us (x : Args) (lr S : BitVec 64) : (pvx x lr S).us = x.us := rfl
omit [XHost] in
theorem pvx_p (x : Args) (lr S : BitVec 64) : (pvx x lr S).p = x.p := rfl
omit [XHost] in
theorem pvx_tys (x : Args) (lr S : BitVec 64) : (pvx x lr S).tys = PaIndRes.mT (rx x) := rfl
omit [XHost] in
theorem pvx_cts (x : Args) (lr S : BitVec 64) : (pvx x lr S).cts = PaIndRes.mC (rx x) := rfl
omit [XHost] in
theorem pvx_rcs (x : Args) (lr S : BitVec 64) : (pvx x lr S).rcs = PaIndRes.mR (rx x) := rfl
omit [XHost] in
theorem pvx_IW (x : Args) (lr S : BitVec 64) : (pvx x lr S).IW = PaIndRes.IWs (rx x) x.tys.length x.cts.length x.rcs.length := rfl
omit [XHost] in
theorem pvx_LW (x : Args) (lr S : BitVec 64) : (pvx x lr S).LW = PaIndRes.LWs (rx x) x.tys.length x.rcs.length := rfl
omit [XHost] in
theorem bx_p (x : Args) (lr S : BitVec 64) (ord : List (IndCtorRec × Handle)) :
    (bx x lr S ord).p = x.p := rfl
omit [XHost] in
theorem bx_m (x : Args) (lr S : BitVec 64) (ord : List (IndCtorRec × Handle)) :
    (bx x lr S ord).m = x.m := rfl
omit [XHost] in
theorem bx_d (x : Args) (lr S : BitVec 64) (ord : List (IndCtorRec × Handle)) :
    (bx x lr S ord).d = x.d := rfl
omit [XHost] in
theorem bx_ds (x : Args) (lr S : BitVec 64) (ord : List (IndCtorRec × Handle)) :
    (bx x lr S ord).ds = x.ds := rfl
omit [XHost] in
theorem bx_LR (x : Args) (lr S : BitVec 64) (ord : List (IndCtorRec × Handle)) :
    (bx x lr S ord).LR = x.LR := rfl
omit [XHost] in
theorem bx_ib (x : Args) (lr S : BitVec 64) (ord : List (IndCtorRec × Handle)) :
    (bx x lr S ord).ib = x.ib := rfl
omit [XHost] in
theorem bx_o (x : Args) (lr S : BitVec 64) (ord : List (IndCtorRec × Handle)) :
    (bx x lr S ord).o = x.o := rfl
omit [XHost] in
theorem bx_oc (x : Args) (lr S : BitVec 64) (ord : List (IndCtorRec × Handle)) :
    (bx x lr S ord).oc = x.oc := rfl
omit [XHost] in
theorem bx_oR (x : Args) (lr S : BitVec 64) (ord : List (IndCtorRec × Handle)) :
    (bx x lr S ord).oR = x.or := rfl
omit [XHost] in
theorem bx_lb (x : Args) (lr S : BitVec 64) (ord : List (IndCtorRec × Handle)) :
    (bx x lr S ord).lb = x.lb := rfl
omit [XHost] in
theorem bx_ub (x : Args) (lr S : BitVec 64) (ord : List (IndCtorRec × Handle)) :
    (bx x lr S ord).ub = x.rb := rfl
omit [XHost] in
theorem bx_ob (x : Args) (lr S : BitVec 64) (ord : List (IndCtorRec × Handle)) :
    (bx x lr S ord).ob = x.ob := rfl
omit [XHost] in
theorem bx_tys (x : Args) (lr S : BitVec 64) (ord : List (IndCtorRec × Handle)) :
    (bx x lr S ord).tys = PaIndRes.mT (rx x) := rfl
omit [XHost] in
theorem bx_cts (x : Args) (lr S : BitVec 64) (ord : List (IndCtorRec × Handle)) :
    (bx x lr S ord).cts = PaIndRes.mC (rx x) := rfl
omit [XHost] in
theorem bx_rcs (x : Args) (lr S : BitVec 64) (ord : List (IndCtorRec × Handle)) :
    (bx x lr S ord).rcs = PaIndRes.mR (rx x) := rfl
omit [XHost] in
theorem bx_ord (x : Args) (lr S : BitVec 64) (ord : List (IndCtorRec × Handle)) :
    (bx x lr S ord).ord = ord := rfl
omit [XHost] in
theorem bx_IW (x : Args) (lr S : BitVec 64) (ord : List (IndCtorRec × Handle)) :
    (bx x lr S ord).IW = PaIndRes.IWs (rx x) x.tys.length x.cts.length x.rcs.length := rfl
omit [XHost] in
theorem bx_LW (x : Args) (lr S : BitVec 64) (ord : List (IndCtorRec × Handle)) :
    (bx x lr S ord).LW = PaIndRes.LWs (rx x) x.tys.length x.rcs.length := rfl
omit [XHost] in
theorem bx_UW (x : Args) (lr S : BitVec 64) (ord : List (IndCtorRec × Handle)) :
    (bx x lr S ord).UW = PaIndRes.RWs (rx x) x.rcs.length 0 := rfl
omit [XHost] in
theorem bx_OW (x : Args) (lr S : BitVec 64) (ord : List (IndCtorRec × Handle)) :
    (bx x lr S ord).OW = ConLecheX86.F2.Prove.F1.PiValidate.finalOrd (pvx x lr S) := rfl

/-! ## Memory lemmas -/

omit [XHost] in
theorem sat_pure {A B F C : SepProp} {φ : Prop} {m : Mem 64}
    (hm : m ⊨ A ∗ B ∗ ((⌜φ⌝ ∗ C) ∗ F)) : φ ∧ m ⊨ A ∗ B ∗ (C ∗ F) := by
  obtain ⟨h, hh, hk⟩ := hm
  rw [sepConj_assoc (⌜φ⌝), sepConj_pure_left_comm, sepConj_pure_left_comm, pure_sepConj] at hh
  exact ⟨hh.1, h, hh.2, hk⟩

/-- A callee's post with a pure fact first, under a WP judgement: the stepping goes on with the fact. -/
theorem wpS_pure {p : Program} {Q : MachineData → Prop} {E : Int64 → MachineData → Prop}
    {s : MachineData} {A B F C : SepProp} {φ : Prop}
    (h : φ → wpS p Q E s (Satisfies (A ∗ B ∗ (C ∗ F)))) :
    wpS p Q E s (Satisfies (A ∗ B ∗ ((⌜φ⌝ ∗ C) ∗ F))) :=
  fun m hm => let ⟨hφ, hm'⟩ := sat_pure hm; h hφ m hm'

/-- A callee's post with an existential first, under a WP judgement: the stepping goes on for every witness. -/
theorem wpS_ex {α : Type} {p : Program} {Q : MachineData → Prop} {E : Int64 → MachineData → Prop}
    {s : MachineData} {A B F : SepProp} {C : α → SepProp}
    (h : ∀ a, wpS p Q E s (Satisfies (A ∗ B ∗ (C a ∗ F)))) :
    wpS p Q E s (Satisfies (A ∗ B ∗ ((∃∗ a, C a) ∗ F))) := by
  intro m hm
  rw [sepExists_sepConj, sepConj_sepExists, sepConj_sepExists] at hm
  obtain ⟨h0, ⟨a, ha⟩, hk⟩ := hm
  exact h a m ⟨h0, ha, hk⟩

omit [XHost] in
/-- The grant after the push: the low 64 bytes, `pa_ind_res`'s 32, the calls' return cell. -/
theorem split104 (r : BitVec 64) :
    memRegion (r - 112#64) 104 = memRegion (r - 112#64) 64 ∗ (memRegion (r - 48#64) 32 ∗ memRegion (r - 16#64) 8) := by
  rw [(memRegion_split _ 64 40 (by decide) : memRegion (r - 112#64) 104 = _),
    (memRegion_split _ 32 8 (by decide) : memRegion (r - 112#64 + BitVec.ofNat 64 64) 40 = _),
    show r - 112#64 + BitVec.ofNat 64 64 = r - 48#64 by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia),
    show r - 48#64 + BitVec.ofNat 64 32 = r - 16#64 by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)]

omit [XHost] in
theorem join96 (r : BitVec 64) :
    memRegion (r - 112#64) 64 ∗ memRegion (r - 48#64) 32 = memRegion (r - 112#64) 96 := by
  rw [(memRegion_split _ 64 32 (by decide) : memRegion (r - 112#64) 96 = _),
    show r - 112#64 + BitVec.ofNat 64 64 = r - 48#64 by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)]

omit [XHost] in
theorem split96 (r : BitVec 64) :
    memRegion (r - 112#64) 96 = memRegion (r - 112#64) 48 ∗ memRegion (r - 64#64) 48 := by
  rw [(memRegion_split _ 48 48 (by decide) : memRegion (r - 112#64) 96 = _),
    show r - 112#64 + BitVec.ofNat 64 48 = r - 64#64 by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)]

omit [XHost] in
/-- The grant at the return: the two 48-byte parts, the return cell, the pushed `rbx`. -/
theorem frame112 (r b : BitVec 64) :
    (memRegion (r - 112#64) 48 ∗ memRegion (r - 64#64) 48 ∗ memRegion (r - 16#64) 8 ∗ ((r - 8#64) ↦₆₄ b)) ⊢
      memRegion (r - BitVec.ofNat 64 112) 112 := by
  have e : memRegion (r - 112#64) 112 = memRegion (r - 112#64) 48 ∗ (memRegion (r - 64#64) 48 ∗
      (memRegion (r - 16#64) 8 ∗ memRegion (r - 8#64) 8)) := by
    rw [(memRegion_split _ 48 64 (by decide) : memRegion (r - 112#64) 112 = _),
      show r - 112#64 + BitVec.ofNat 64 48 = r - 64#64 by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia),
      (memRegion_split _ 48 16 (by decide) : memRegion (r - 64#64) 64 = _),
      show r - 64#64 + BitVec.ofNat 64 48 = r - 16#64 by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia),
      (memRegion_split _ 8 8 (by decide) : memRegion (r - 16#64) 16 = _),
      show r - 16#64 + BitVec.ofNat 64 8 = r - 8#64 by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)]
  rw [show r - BitVec.ofNat 64 112 = r - 112#64 from rfl, e]
  exact SepProp.sepConj_mono_right (SepProp.sepConj_mono_right (SepProp.sepConj_mono_right
    (pointsTo64_memRegion _ _)))

/-- A callee's stack at the calls of `pa_ind` (`rsp` = the entry's `- 8`, then the return cell). -/
theorem stk_at {r : BitVec 64} {d : Nat} (hsr : X86WP.RdOK (r - BitVec.ofNat 64 112) (112 + 8))
    (hsw : X86WP.WrOK (r - BitVec.ofNat 64 112) (112 + 8)) (hd : d ≤ 96) : StackAt d (r - 8#64 - 8#64) := by
  have e : ((r - 8#64 - 8#64 - BitVec.ofNat 64 d) - (r - BitVec.ofNat 64 112)).toNat = 96 - d := by
    have := r.isLt
    simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; lia
  exact ⟨hsr.within (by rw [e]; lia), hsw.within (by rw [e]; lia)⟩

omit [XHost] in
/-- A give-up's memory: any heap, the caller's frame `R` kept. -/
theorem any_fr {fr Q R : SepProp} {m : DataMem} (hfr : fr ⊢ R ∗ Q) (hm : m ⊨ anyHeap ∗ fr) : m ⊨ anyHeap ∗ R := by
  have h1 := SepProp.Satisfies.mono (SepProp.sepConj_mono (SepProp.entails_refl _) hfr) hm
  rw [SepProp.sepConj_comm R Q, ← SepProp.sepConj_assoc] at h1
  exact SepProp.Satisfies.mono (SepProp.sepConj_mono_left (SepProp.entails_anyHeap _)) h1

/-- A callee's give-up is `pa_ind`'s: `r14`, `r15`, DF and the machine constants are the entry's at the call. -/
theorem giveup_end {x : Args} {R : SepProp} {ra : Int64} {t s0 : MachineData} {n : Nat} {fr Q : SepProp}
    {ra' a' : Int64} {s' : MachineData}
    (hg : ConLecheX86.Prove.F1.GiveUpAt (callEntry s0 ra').noMem a' s'.noMem) (hm : s'.dmem ⊨ anyHeap ∗ fr)
    (h14 : s0.regs.r14 = t.regs.r14) (h15 : s0.regs.r15 = t.regs.r15) (hk : Kept t s0)
    (hfr : fr ⊢ R ∗ Q) :
    X86WP.Runs a' s' ((cuts x R ra t).Tgt (indC.Outcome D x R ra t) n) :=
  X86WP.Runs.done (Or.inl (Or.inr ⟨⟨hg.1, hg.2.1.trans h14, hg.2.2.1.trans h15, hg.2.2.2.1,
    hg.2.2.2.2.1.trans hk.1, hg.2.2.2.2.2.1.trans hk.2.1, hg.2.2.2.2.2.2.1.trans hk.2.2.1,
    hg.2.2.2.2.2.2.2.trans hk.2.2.2⟩, any_fr hfr hm⟩))

/-! ## Pure facts -/

omit [XHost] in
theorem iws_len (x : Args) (a b c : Nat) : (PaIndRes.IWs (rx x) a b c).length = x.IW.length := PaIndRes.sel_length

omit [XHost] in
theorem lws_len (x : Args) (a b : Nat) : (PaIndRes.LWs (rx x) a b).length = x.LW.length := PaIndRes.sel_length

omit [XHost] in
theorem rws_len (x : Args) (a b : Nat) : (PaIndRes.RWs (rx x) a b).length = x.RW.length := PaIndRes.sel_length

omit [XHost] in
/-- ORD after `pi_validate` keeps its length. -/
theorem final_len (y : ConLecheX86.F2.Prove.F1.PiValidate.Args) (h : 2 * y.cts.length ≤ y.OW.length) :
    (ConLecheX86.F2.Prove.F1.PiValidate.finalOrd y).length = y.OW.length := by
  simp only [ConLecheX86.F2.Prove.F1.PiValidate.finalOrd, ConLecheX86.F2.Prove.F1.PvCtors.ctorsOut, List.length_mapIdx]
  exact ConLecheX86.F2.Prove.F1.PiValidate.ordOut_len h

omit [XHost] in
/-- `pa_ind_res`'s resolved rules are `pa_ind_build`'s rule view. -/
theorem rules_of {nm ex : Rsv} {rb : BitVec 64} {RW IW : List (BitVec 64)} {or : Nat} {rcs : List IndRecRec}
    (h : PaIndRes.RcsRules nm ex rb RW IW or rcs) :
    ∀ k (hk : k < rcs.length), PaIndBuild.RusAt nm ex rb RW IW (or + 15 * k) rcs[k] := by
  intro k hk
  obtain ⟨hc, off, hp, hb, hu⟩ := h k hk
  exact ⟨hc, off, hp, hb, fun j hj => ⟨(hu j hj).1, (hu j hj).2.1, (hu j hj).2.2⟩⟩

omit [XHost] in
theorem mT_len (x : Args) : (PaIndRes.mT (rx x)).length = x.tys.length := List.length_map _
omit [XHost] in
theorem mC_len (x : Args) : (PaIndRes.mC (rx x)).length = x.cts.length := List.length_map _
omit [XHost] in
theorem mR_len (x : Args) : (PaIndRes.mR (rx x)).length = x.rcs.length := List.length_map _

omit [XHost] in
/-- The mixed records with their `levelParams` renumbered too are the renumbered ones. -/
theorem lpT (x : Args) : (PaIndRes.mT (rx x)).map (lpTy x.ren.names.word) = x.tys.map (typeIds x.ren.names.word x.ren.exprs.word) := List.map_map ..
omit [XHost] in
theorem lpC (x : Args) : (PaIndRes.mC (rx x)).map (lpCt x.ren.names.word) = x.cts.map (ctorIds x.ren.names.word x.ren.exprs.word) := List.map_map ..
omit [XHost] in
theorem lpR (x : Args) : (PaIndRes.mR (rx x)).map (lpRc x.ren.names.word) = x.rcs.map (recIds x.ren.names.word x.ren.exprs.word) := List.map_map ..

omit [XHost] in
/-- The model's step of the inductive record: `validateIndH` then `indBlockH` (M5's `declOfH`), over the renumbered records: `validateIndH` does not read the `levelParams`, which the
memory still held raw when `pi_validate` ran (`validateIndH_lp`). -/
theorem step_of {x : Args} {lr S : BitVec 64} {ordered : List (IndCtorRec × Handle)} {d' : DeclImg}
    (hv : validateIndH x.p (PaIndRes.mT (rx x)) (PaIndRes.mC (rx x)) (PaIndRes.mR (rx x)) = .ok (ordered, ValLink.nPdOf (PaIndRes.mT (rx x))))
    (hb : PaIndBuild.BuildOK (bx x lr S ordered) d') : IndStep x d' := by
  obtain ⟨dh, hdh, hds, h1, h2, h3, h4⟩ := hb
  refine ⟨dh, ?_, hds, h1, h2, h3, h4⟩
  have hv' := validateIndH_lp x.ren.names.word x.p (PaIndRes.mT (rx x)) (PaIndRes.mC (rx x)) (PaIndRes.mR (rx x))
  rw [hv, lpT, lpC, lpR] at hv'
  simp only [recG, declIds, declOfH, hv', Except.map, bind, Except.bind]
  rw [← lpT, ← lpR]
  exact hdh

/-- A return of `pa_ind`: what the contract's outcome asks, from the step and the memory. -/
theorem ind_ret {x : Args} {R : SepProp} {ra : Int64} {t st : MachineData} {d' : DeclImg}
    {IW LW RW OW : List (BitVec 64)}
    (hrsp : st.regs.rsp.toBitVec = t.regs.rsp.toBitVec + 8#64) (hdf : st.df = false)
    (hsaved : Kraken.X64.SysV.SavedRegs t st) (hkept : Kept t st) (hstep : IndStep x d')
    (hbk : BufsKept x IW LW RW OW)
    (hm : st.dmem ⊨ (t.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗ memRegion (t.regs.rsp.toBitVec - BitVec.ofNat 64 112) 112 ∗
      (Cells x t.regs.r14.toBitVec t.regs.rdi.toBitVec d' IW LW RW OW ∗ R)) :
    indC.Outcome D x R ra t ⟨st, ra⟩ := by
  refine Or.inl ⟨rfl, ⟨hrsp, hdf, hsaved, ?_⟩, hkept, trivial⟩
  apply sysv_ret_mem (by decide)
  refine SepProp.Satisfies.mono (SepProp.sepConj_mono (pointsTo64_memRegion _ _)
    (SepProp.sepConj_mono_right (SepProp.sepConj_mono_left ?_))) hm
  show _ ⊢ ∃∗ d' : DeclImg, ∃∗ IW : List (BitVec 64), ∃∗ LW : List (BitVec 64), ∃∗ RW : List (BitVec 64),
    ∃∗ OW : List (BitVec 64), ⌜IndStep x d' ∧ BufsKept x IW LW RW OW⌝ ∗
      Cells x t.regs.r14.toBitVec t.regs.rdi.toBitVec d' IW LW RW OW
  refine SepProp.entails_trans ?_ (SepProp.sepExists_intro d')
  refine SepProp.entails_trans ?_ (SepProp.sepExists_intro IW)
  refine SepProp.entails_trans ?_ (SepProp.sepExists_intro LW)
  refine SepProp.entails_trans ?_ (SepProp.sepExists_intro RW)
  refine SepProp.entails_trans ?_ (SepProp.sepExists_intro OW)
  exact SepProp.pure_intro ⟨hstep, hbk⟩

set_option linter.unusedSimpArgs false in
set_option maxHeartbeats 4000000 in
theorem r_entry {k : Nat} (hk : XInfixAt code k)
    (hu : PvUnsafe.pvUnsafeC.Meets 0 (Kraken.Labels.label! "pv_unsafe"))
    (hf : PvFlags.pvFlagsC.Meets 0 (Kraken.Labels.label! "pv_flags"))
    (hn : PvNParams.pvNParamsC.Meets 0 (Kraken.Labels.label! "pv_nparams"))
    (hres : PaIndRes.iresC.Meets 32 (Kraken.Labels.label! "pa_ind_res"))
    (hval : ConLecheX86.F2.Prove.F1.PiValidate.piValidateC.Meets ConLecheX86.F2.Prove.F1.PiValidate.D (Kraken.Labels.label! "pi_validate"))
    (hbld : PaIndBuild.buildC.Meets 48 (Kraken.Labels.label! "pa_ind_build"))
    (x : Args) (R : SepProp) (ra : Int64) (t : MachineData) :
    (cuts x R ra t).Region (indC.Outcome D x R ra t) .entry := by
  xenter hk
  obtain ⟨hsp, ⟨hbx, hbp, h12, h13, h14, h15⟩, hdf, hkept, hal, hdi, ⟨hA, hB⟩, hacc, hstk⟩ := hpre
  have hstk' := hstk
  obtain ⟨hsr, hsw⟩ := hstk'
  have hacc' := hacc
  obtain ⟨⟨hS, hDB, hBB⟩, hNM, hEX, hLR, hIB, hLB, hRB, hOB, hAB, hNA⟩ := hacc'
  have hA' := hA
  obtain ⟨hRA, hib0, hib64, hlb64, hrb64, hob64, hwf, harena, hstr, hhd, hnn0, hds, hbb64, htab⟩ := hA'
  have hRA' := hRA
  obtain ⟨hLRl, hL2, hL3, hL4, hL5, hL6, hL7, hT, hC, hR, hU, hLay, hnm, hex, hcap, hiw, hlw, hrw⟩ := hRA'
  have hLR12 : x.LR.length = 12 := hLRl
  rw [show indC.pre x t.noMem = Cells x t.regs.r14.toBitVec t.regs.rdi.toBitVec x.d x.IW x.LW x.RW x.OW from rfl,
    ← h14, ← hdi]
  simp only [Cells]
  xrun hk
  rw [split104]
  xcallHe hu with (⟨x.ib, x.IW, x.o, x.tys⟩ : PvUnsafe.Args) (frame := frv1)
  case hd => decide
  case hmem =>
    simp only [PvUnsafe.pvUnsafeC]
    xnormt
    xent
  case hal => show (s.regs.rsp.toBitVec - 8#64).toNat % 16 = 0; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  case hdf => exact hdf
  case hargs =>
    show PvUnsafe.ArgsOK _ _ _
    unfold PvUnsafe.ArgsOK
    exact ⟨hL2, hL3, hT.1, hiw, fun i hi => (hT.2 i hi).isUnsafe⟩
  case hend =>
    intro ra' a' s' hg hm'
    exact giveup_end hg hm' h14 h15 hkept (by xent)
  case hacc => exact RdOK.of_wr hIB
  case hstk => exact stk_at hsr hsw (by decide)
  intro sv1 _
  xrun hk
  xcallHe hf with (⟨x.ib, x.IW, x.o, x.tys⟩ : PvFlags.Args) (frame := frv2)
  case hd => decide
  case hmem =>
    simp only [PvUnsafe.pvUnsafeC, PvFlags.pvFlagsC]
    xnormt
    xent
  case hal => show (s.regs.rsp.toBitVec - 8#64).toNat % 16 = 0; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  case hdf => rfl
  case hargs =>
    show PvFlags.ArgsOK _ _ _
    unfold PvFlags.ArgsOK
    exact ⟨hL2, hL3, hT.1, hiw, fun i hi => (hT.2 i hi).flags⟩
  case hend =>
    intro ra' a' s' hg hm'
    exact giveup_end hg hm' h14 h15 hkept (by xent)
  case hacc => exact RdOK.of_wr hIB
  case hstk => exact stk_at hsr hsw (by decide)
  intro sv2 _
  xrun hk
  xcallHe hn with (⟨x.ib, x.IW, x.o, x.tys⟩ : PvNParams.Args) (frame := frv3)
  case hd => decide
  case hmem =>
    simp only [PvFlags.pvFlagsC, PvNParams.pvNParamsC]
    xnormt
    xent
  case hal => show (s.regs.rsp.toBitVec - 8#64).toNat % 16 = 0; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  case hdf => rfl
  case hargs =>
    show PvNParams.ArgsOK _ _ _
    unfold PvNParams.ArgsOK
    exact ⟨hL2, hL3, hT.1, hiw, fun i hi => (hT.2 i hi).numParams⟩
  case hend =>
    intro ra' a' s' hg hm'
    exact giveup_end hg hm' h14 h15 hkept (by xent)
  case hacc => exact RdOK.of_wr hIB
  case hstk => exact stk_at hsr hsw (by decide)
  intro sv3 _
  xrun hk
  xcallHe hres with (rx x) (frame := fr1)
  case hd => decide
  case hmem =>
    simp only [PvNParams.pvNParamsC, PaIndRes.iresC, PaIndRes.Cells, Cells, rx_p, rx_m, rx_LR, rx_ib, rx_IW, rx_o, rx_oc, rx_or, rx_lb, rx_LW, rx_rb, rx_RW, rx_tys, rx_cts, rx_rcs]
    xnormt
    xent
  case hal => show (s.regs.rsp.toBitVec - 8#64).toNat % 16 = 0; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  case hdf => rfl
  case hargs => exact hRA
  case hend =>
    intro ra' a' s' hg hm'
    exact giveup_end hg hm' h14 h15 hkept (by xent)
  case hacc => exact ⟨hS, hNM, hEX, hLR, hIB, hLB, hRB⟩
  case hstk => exact stk_at hsr hsw (by decide)
  intro s1 _
  simp only [PaIndRes.iresC]
  refine wpS_pure (fun hres1 => ?_)
  obtain ⟨hvT, hvC, hvR, hvU, hcnt⟩ := hres1
  xrun hk
  xcallHe hval with (pvx x s.regs.rdi.toBitVec s.regs.r14.toBitVec) (frame := fr2)
  case hd => decide
  case hmem =>
    simp only [ConLecheX86.F2.Prove.F1.PiValidate.piValidateC, ConLecheX86.F2.Prove.F1.PiValidate.Cells, PaIndRes.Cells, ConLecheX86.F2.Prove.F1.PiValidate.D, pvx_lr, pvx_LR, pvx_S, pvx_ob, pvx_OW, pvx_ib, pvx_o, pvx_oc, pvx_or, pvx_lb, pvx_B, pvx_us, pvx_p, pvx_tys, pvx_cts, pvx_rcs, pvx_IW, pvx_LW, rx_p, rx_m, rx_LR, rx_ib, rx_IW, rx_o, rx_oc, rx_or, rx_lb, rx_LW, rx_rb, rx_RW, rx_tys, rx_cts, rx_rcs]
    xnormt
    rw [← join96]
    xent
  case hal => show (s.regs.rsp.toBitVec - 8#64).toNat % 16 = 0; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  case hdf => rfl
  case hargs =>
    show ConLecheX86.F2.Prove.F1.PiValidate.ArgsOK _ _
    unfold ConLecheX86.F2.Prove.F1.PiValidate.ArgsOK
    exact ⟨rfl, rfl, hB, hLRl, hL2, by rw [pvx_tys, mT_len]; exact hL3, hL4, by rw [pvx_cts, mC_len]; exact hL5, hL6, by rw [pvx_rcs, mR_len]; exact hL7,
      ⟨hvT, hvC, hvR, by rw [show (pvx x s.regs.rdi.toBitVec s.regs.r14.toBitVec).IW.length = x.IW.length from
          iws_len x _ _ _]; exact hiw,
        by rw [show (pvx x s.regs.rdi.toBitVec s.regs.r14.toBitVec).LW.length = x.LW.length from lws_len x _ _]
           lia⟩,
      hib0, by rw [show (pvx x s.regs.rdi.toBitVec s.regs.r14.toBitVec).IW.length = x.IW.length from
          iws_len x _ _ _]; exact hib64, hob64, hwf, harena, hstr, hhd⟩
  case hend =>
    intro ra' a' s' hg hm'
    exact giveup_end hg hm' h14 h15 hkept (by xent)
  case hacc =>
    refine ⟨by show RdOK _ (8 * x.LR.length); rw [hLR12]; exact hLR,
      RdOK.within_wr hS (by
        show ((s.regs.r14.toBitVec + 824#64) - s.regs.r14.toBitVec).toNat + 16 ≤ 4096
        rw [X86WP.bv_add_sub_cancel_left]; decide), hOB,
      RdOK.of_wr (by show WrOK x.ib (8 * (PaIndRes.IWs (rx x) _ _ _).length); rw [iws_len]; exact hIB),
      RdOK.of_wr (by show WrOK x.lb (8 * (PaIndRes.LWs (rx x) _ _).length); rw [lws_len]; exact hLB), hAB⟩
  case hstk => exact stk_at hsr hsw (by decide)
  intro s2 hR2
  obtain ⟨hrax, ordered, hvalid, hordlen, howl, hent⟩ := hR2
  have hfl : (ConLecheX86.F2.Prove.F1.PiValidate.finalOrd (pvx x s.regs.rdi.toBitVec s.regs.r14.toBitVec)).length = x.OW.length :=
    final_len _ howl
  simp only [ConLecheX86.F2.Prove.F1.PiValidate.piValidateC, ConLecheX86.F2.Prove.F1.PiValidate.Cells, ConLecheX86.F2.Prove.F1.PiValidate.D, pvx_lr, pvx_LR, pvx_S, pvx_ob, pvx_OW, pvx_ib, pvx_o, pvx_oc, pvx_or, pvx_lb, pvx_B, pvx_us, pvx_p, pvx_tys, pvx_cts, pvx_rcs, pvx_IW, pvx_LW]
  xrun hk
  xcallHe hbld with (bx x s.regs.rdi.toBitVec s.regs.r14.toBitVec ordered) (frame := fr3)
  case hd => decide
  case hmem =>
    simp only [PaIndBuild.buildC, PaIndBuild.Bufs, bx_p, bx_m, bx_d, bx_ds, bx_LR, bx_ib, bx_o, bx_oc, bx_oR, bx_lb, bx_ub, bx_ob, bx_tys, bx_cts, bx_rcs, bx_ord, bx_IW, bx_LW, bx_UW, bx_OW]
    xnormt
    rw [split96]
    xent
  case hal => show (s.regs.rsp.toBitVec - 8#64).toNat % 16 = 0; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  case hdf => rfl
  case hargs =>
    show PaIndBuild.InOK _
    exact ⟨hLRl, hL2, by rw [bx_tys, mT_len]; exact hL3, hL4, by rw [bx_cts, mC_len]; exact hL5, hL6, by rw [bx_rcs, mR_len]; exact hL7, hvT, hvC, hvR, rules_of hvU, hcnt,
      ⟨hordlen, by show 2 * (PaIndRes.mC (rx x)).length ≤ (ConLecheX86.F2.Prove.F1.PiValidate.finalOrd _).length; rw [hfl]; exact howl,
        fun k hk' => hent k hk'⟩,
      by show x.ib.toNat + 8 * (PaIndRes.IWs (rx x) _ _ _).length < _; rw [iws_len]; exact hib64,
      by show x.lb.toNat + 8 * (PaIndRes.LWs (rx x) _ _).length < _; rw [lws_len]; exact hlb64,
      by show x.rb.toNat + 8 * (PaIndRes.RWs (rx x) _ _).length < _; rw [rws_len]; exact hrb64,
      by show x.ob.toNat + 8 * (ConLecheX86.F2.Prove.F1.PiValidate.finalOrd _).length < _; rw [hfl]; exact hob64,
      hnm, fun k h e => (hhd.1 k h e).1, fun k h e => (hhd.2 k h e).1, hcap, hnn0, hds, hbb64, htab⟩
  case hend =>
    intro ra' a' s' hg hm'
    exact giveup_end hg hm' h14 h15 hkept (by xent)
  case hacc =>
    exact ⟨⟨hS, hDB, hBB⟩, hNM, by show RdOK _ (8 * x.LR.length); rw [hLR12]; exact hLR,
      RdOK.of_wr (by show WrOK x.ob (8 * (ConLecheX86.F2.Prove.F1.PiValidate.finalOrd _).length); rw [hfl]; exact hOB),
      RdOK.of_wr (by show WrOK x.ib (8 * (PaIndRes.IWs (rx x) _ _ _).length); rw [iws_len]; exact hIB),
      RdOK.of_wr (by show WrOK x.lb (8 * (PaIndRes.LWs (rx x) _ _).length); rw [lws_len]; exact hLB),
      RdOK.of_wr (by show WrOK x.rb (8 * (PaIndRes.RWs (rx x) _ _).length); rw [rws_len]; exact hRB), hNA⟩
  case hstk => exact stk_at hsr hsw (by decide)
  intro s3 _
  simp only [PaIndBuild.buildC]
  refine wpS_ex (fun d' => ?_)
  refine wpS_pure (fun hbuild => ?_)
  xrun hk
  xend
  refine ind_ret (d' := d') (IW := PaIndRes.IWs (rx x) x.tys.length x.cts.length x.rcs.length)
    (LW := PaIndRes.LWs (rx x) x.tys.length x.rcs.length) (RW := PaIndRes.RWs (rx x) x.rcs.length 0)
    (OW := ConLecheX86.F2.Prove.F1.PiValidate.finalOrd (pvx x s.regs.rdi.toBitVec s.regs.r14.toBitVec)) ?_ rfl
    ⟨hbx, hbp, h12, h13, h14, h15⟩ hkept (step_of hvalid hbuild) ⟨iws_len x _ _ _, lws_len x _ _, rws_len x _ _, hfl⟩ ?_
  · show s.regs.rsp.toBitVec + 8#64 = t.regs.rsp.toBitVec + 8#64
    rw [hsp]
  · rw [← hsp, ← h14, ← hdi]
    refine SepProp.Satisfies.mono (SepProp.sepConj_mono_right (SepProp.sepConj_mono_left
      (frame112 s.regs.rsp.toBitVec s.regs.rbx.toBitVec))) ?_
    simp only [Cells, PaIndBuild.Bufs, bx_p, bx_m, bx_d, bx_ds, bx_LR, bx_ib, bx_o, bx_oc, bx_oR, bx_lb, bx_ub, bx_ob, bx_tys, bx_cts, bx_rcs, bx_ord, bx_IW, bx_LW, bx_UW, bx_OW] at hm ⊢
    xsep hm

theorem pa_ind_meets_code {k : Nat} (hk : XInfixAt code k)
    (hu : PvUnsafe.pvUnsafeC.Meets 0 (Kraken.Labels.label! "pv_unsafe"))
    (hf : PvFlags.pvFlagsC.Meets 0 (Kraken.Labels.label! "pv_flags"))
    (hn : PvNParams.pvNParamsC.Meets 0 (Kraken.Labels.label! "pv_nparams"))
    (hres : PaIndRes.iresC.Meets 32 (Kraken.Labels.label! "pa_ind_res"))
    (hval : ConLecheX86.F2.Prove.F1.PiValidate.piValidateC.Meets ConLecheX86.F2.Prove.F1.PiValidate.D (Kraken.Labels.label! "pi_validate"))
    (hbld : PaIndBuild.buildC.Meets 48 (Kraken.Labels.label! "pa_ind_build")) :
    indC.Meets D (Kraken.Labels.label! "pa_ind") := by
  intro x R ra t hcall hargs hacc hstk
  have hmem := sysv_call_heap (by decide) hcall
  obtain ⟨hal, hdf, _⟩ := hcall
  exact (cuts x R ra t).runs_label (fun | .entry => r_entry hk hu hf hn hres hval hbld x R ra t)
    .entry rfl ⟨rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, hdf, ⟨rfl, rfl, rfl, rfl⟩, hal, rfl, hargs, hacc, hstk⟩ hmem

end ConLecheX86.F2.Prove.F1.PaInd
