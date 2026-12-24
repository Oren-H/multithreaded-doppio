import ConLecheX86.F2.Prove.Kept.SecondXSet
import X86WP.Loop.Tactic

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Prove.Kept
open ConLecheX86.Model.FormSets (setOf count)

namespace ConLecheX86.F2.Prove.Kept.SecondX

variable [XHost]

/-- The one cut: the entry. -/
def pcuts (x : X2PutArgs) (R : SepProp) (ra : Int64) (t : MachineData) : Cuts Unit where
  lab _ := "kr_x2_put"
  pre _ s := s = t
  mem _ _ := Satisfies (X2HeldIs t.regs.r14.toBitVec x.b x.off x.m ∗ ((t.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗ R))
  meas _ _ := 0

/-- The return. -/
theorem p_ret {x : X2PutArgs} {R : SepProp} {ra : Int64} {t st : MachineData} (hkept : Kept t st) (hdf : st.df = false) (hrsp : st.regs.rsp.toBitVec = t.regs.rsp.toBitVec + 8#64)
    (hsv : Kraken.X64.SysV.SavedRegs t st) (hk : KeptC t st) (hm : st.dmem ⊨ X2HeldIs t.regs.r14.toBitVec x.b x.off (takeIs x.off x.m x.h (BitVec.ofNat 32 x.v)) ∗ ((t.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗ R)) :
    x2PutC.Outcome 0 x R ra t ⟨st, ra⟩ := by
  refine Or.inl ⟨rfl, ⟨hrsp, hdf, hsv, ?_⟩, hkept, ⟨hk.rdx, hk.rsi, hk.rdi, hk.r9, hk.r11⟩⟩
  refine sysv_ret_mem (by decide) (Satisfies.mono ?_ hm)
  rw [memRegion_zero, emp_sepConj]
  refine entails_trans ?_ (sepConj_mono_left (pointsTo64_memRegion _ ra.toBitVec))
  exact Entails.of_eq (by simp only [x2PutC, MachineData.noMem]; ac_rfl)

set_option maxHeartbeats 4000000 in
theorem r_put {k : Nat} (hk : XInfixAt codePut k) (x : X2PutArgs) (R : SepProp) (ra : Int64) (t : MachineData) (hargs : x2PutC.args x t.noMem) (hacc : x2PutC.acc x t.noMem)
    (hdf : t.df = false) (hstk : StackOK 0 t) (i : Unit) : (pcuts x R ra t).Region (x2PutC.Outcome 0 x R ra t) i := by
  xenter hk
  subst hpre
  obtain ⟨hdi, h0, hh, hdx, hv0⟩ := hargs
  obtain ⟨hS, hA⟩ := hacc
  replace hdi : s.regs.rdi.toBitVec.toNat = x.h := hdi
  replace hdx : s.regs.rdx.toBitVec.toNat % 2 ^ 32 = x.v := hdx
  replace hS : WrOK s.regs.r14.toBitVec 4096 := hS
  have hrs : RdOK s.regs.rsp.toBitVec 8 := hstk.ret (by decide)
  refine wpS_heldIs fun i hi hib => ?_
  obtain ⟨m', hc, -⟩ := hi.core
  have hq := ConLecheX86.Model.FormSets.setOf_lt x.h
  have hcn := places_count
  have hp : 4 * setOf x.h + 4 ≤ i.ws.length := by rw [hc.len]; lia
  have ha := set_addr (b := i.base) hdi hh
  obtain ⟨a, haa⟩ : ∃ a, i.base + BitVec.ofNat 64 (8 * (4 * setOf x.h)) = a := ⟨_, rfl⟩
  have hwa : WrOK a 32 := by
    have h4 : count = 4194304 := rfl
    have h5 := x2Bytes_eq
    rw [← haa]; rw [← hib] at hA; exact hA.sub _ 32 (by lia)
  have hw := place_word hdi hh hdx
  simp only [X2Cells]
  rw [set_cells i.base hp, haa]
  xstep 3
  ·
    rename_i h3
    xrun hk
    xend
    have hoff : x.off = true := by
      cases ho : x.off with
      | true => rfl
      | false =>
        rw [ho] at hi
        have h1 : i.top = if x.m.isEmpty then 1 else 2 := X2Rel.top hi
        rw [h1] at h3
        cases he : x.m.isEmpty <;> rw [he] at h3 <;> exact absurd h3 (by decide)
    refine p_ret ⟨rfl, rfl, rfl, rfl⟩ hdf rfl ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ ⟨rfl, rfl, rfl, rfl, rfl⟩ ?_
    rw [takeIs_off hoff]
    refine Satisfies.mono (sepConj_mono_left (heldIs_intro hi hib)) ?_
    simp only [X2Cells]
    rw [set_cells i.base hp, haa]
    xsep hm
  rename_i h3
  have hoff : x.off = false := by
    cases ho : x.off with
    | false => rfl
    | true =>
      rw [ho] at hi
      have h1 : i.top = x2Top := hi.1
      rw [h1] at h3
      exact absurd h3 (by decide)
  have hv : x.v < 2 ^ 32 := by rw [← hdx]; exact Nat.mod_lt _ (by decide)
  rw [hoff] at hi
  have hi' : X2Rel i x.m := hi
  have hn := hi'.push h0 hh hv0 hv
  xstep 3
  rw [ha, haa]
  xstep 9
  rw [hw]
  xrun hk
  xend
  refine p_ret ⟨rfl, rfl, rfl, rfl⟩ hdf rfl ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ ⟨rfl, rfl, rfl, rfl, rfl⟩ ?_
  rw [takeIs_on hoff, show (BitVec.ofNat 32 x.v).toNat = x.v by rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt hv, hoff]
  refine Satisfies.mono (sepConj_mono_left (heldIs_intro (off := false) hn hib)) ?_
  simp only [X2Cells]
  rw [push_cells i.base _ hp, haa]
  xsep hm

theorem put_meets_code {k : Nat} (hk : XInfixAt codePut k) : x2PutC.Meets 0 (Kraken.Labels.label! "kr_x2_put") := by
  intro x R ra t hcall hargs hacc hstk
  have hmem := sysv_call_heap (by decide) hcall
  obtain ⟨-, hdf, _⟩ := hcall
  rw [memRegion_zero, emp_sepConj] at hmem
  refine (pcuts x R ra t).runs_label (fun i => r_put hk x R ra t hargs hacc hdf hstk i) () rfl rfl ?_
  show t.dmem ⊨ _
  exact Satisfies.mono (Entails.of_eq (by simp only [x2PutC, MachineData.noMem]; ac_rfl)) hmem

end ConLecheX86.F2.Prove.Kept.SecondX
