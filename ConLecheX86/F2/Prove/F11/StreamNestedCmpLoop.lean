import ConLecheX86.F2.Prove.F11.StreamNestedLev
import ConLecheX86.F2.Prove.F11.G4Callees
import ConLecheX86.F2.Prove.F11.KCallees
import ConLecheX86.F2.Prove.F11.StreamForm
import ConLecheX86.F2.Prove.F11.StreamNestedOkCode
import ConLecheX86.F2.Prove.F11.Tier
import ConLecheX86.F2.Prove.F11.TierCall
import ConLecheX86.F2.Prove.F11.View
import ConLecheX86.F2.Prove.F11.WalkArena
import ConLecheX86.F2.Prove.F7.KArm
import ConLecheX86.F2.Prove.F7.KCall
import ConLecheX86.F2.Prove.F7.KFacts
import ConLecheX86.F2.Prove.F7.KOut
import ConLecheX86.F2.Prove.F7.Knot
import ConLecheX86.F2.Prove.F7.OffCycle
import ConLecheX86.F2.Prove.F11.StreamRecsCheck
import ConLecheX86.F2.Store.Store2
import ConLecheX86.F2.Gen.OpenIf

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Model.Ind
open_if_ns ConLecheX86.Prove.F7
open_if_ns ConLecheX86.F2.Prove.F7

namespace ConLecheX86.F2.Prove.F11.StreamNested
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F11 ConLecheX86.Prove.F11.StreamNested

open_if_ns ConLecheX86.F2.Prove.F11
open ConLecheX86.F2.Prove.F11.StreamNestedOkCode (code code_eq_text)

set_option linter.unusedSectionVars false

/-! ## Helpers -/

/-- The spine at `c` is empty, or `c` is an application node whose argument is the list's last. -/
private theorem cmp_spine_inv {st : Store} {c : Handle} {l : List Handle} (h : SpineAt st c l) :
    l = [] ∨ ∃ f x as, l = as ++ [x] ∧ st.viewE? c = some (.app f x) ∧ SpineAt st f as := by
  cases h with
  | nil c => exact Or.inl rfl
  | snoc hv hr => exact Or.inr ⟨_, _, _, rfl, hv, hr⟩

/-- `l.take (n + 1)` is `l.take n` with `l[n]` appended. -/
private theorem cmp_take_succ {l : List Handle} {n : Nat} (h : n < l.length) :
    l.take (n + 1) = l.take n ++ [l[n]] := by
  rw [List.take_add_one, List.getElem?_eq_getElem h]; rfl

/-- Two lists of the same length that agree at every index are equal. -/
private theorem cmp_list_eq {l1 l2 : List Handle} (hl : l1.length = l2.length)
    (h : ∀ j, j < l1.length → l1[j]? = l2[j]?) : l1 = l2 := by
  apply List.ext_getElem?
  intro j
  rcases Nat.lt_or_ge j l1.length with hj | hj
  · exact h j hj
  · rw [List.getElem?_eq_none hj, List.getElem?_eq_none (by omega)]

/-- The `j`-th 32-bit cell of the buffer holds the `j`-th interned value. -/
private theorem cmp_mapD {vs : List Handle} {j : Nat} (hj : j < vs.length) :
    (List.map (BitVec.ofNat 32) vs).getD j 0#32 = BitVec.ofNat 32 (vs[j]'hj) := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem hj]; rfl

variable (T : TierI) [XHost] (FR : Store → RO → BitVec 64 → TargetMajor → Nat → Prop)

set_option maxHeartbeats 8000000 in
theorem r_cmp {k : Nat} (hk : XInfixAt code k) (nd : Nat) (a : IArgs T NestedArgs) (R : SepProp) (ra : Int64)
    (t : MachineData) (g : G T) :
    (cuts T FR nd a R ra t).Region ((C T FR nd).Outcome 0 a R ra t) (.cmp g) := by
  xenter hk
  obtain ⟨hBs, hsp, hrb, hrcx, hi, hlenA, hr13, hrsi, hrax, hpsl, hbsl, hspine, hagree, hmd, hv32⟩ := hpre
  obtain ⟨hdf, hkept, h14s, h15s, hEF, hrep, hgeo, hka, hext, hφ, hext_pk, hrt0, hfrt, hroom, hfire⟩ := id hBs
  have h15 : s.regs.r15.toBitVec = a.B := by rw [h15s]; exact hEF.h15
  have hok := hrep.1
  have hlim := hEF.hlim
  have htsp := t.regs.rsp.toBitVec.isLt
  have hroomB : a.lim.toNat + 40 + bsz T g a.a ≤ t.regs.rsp.toBitVec.toNat := hrb
  have hge : 4 * (g.pins.length + nB a.a) + 32 ≤ bsz T g a.a := by unfold bsz; omega
  have hal : 4 * g.args.length + 32 ≤ bsz T g a.a := by rw [hlenA]; exact hge
  have hws32 : g.x.img.us.length ≤ 2 ^ 32 := hok.arena.len ▸ hok.wf2.cap_le
  have hBs' : ∀ s' : MachineData, s'.df = false → Kept t s' → s'.regs.r14 = t.regs.r14 →
      s'.regs.r15 = t.regs.r15 → Bs T nd a t s' g := fun _ q1 q2 q3 q4 =>
    ⟨q1, q2, q3, q4, hEF, hrep, hgeo, hka, hext, hφ, hext_pk, hrt0, hfrt, hroom, hfire⟩
  rcases cmp_spine_inv hspine with h0 | ⟨f, x, as, hl, hv, hrest⟩
  · exfalso
    have hh := congrArg List.length h0
    simp only [List.length_take, List.length_nil] at hh
    omega
  have hKlt : g.args.length - g.i - 1 < g.args.length := by omega
  have hlas : as.length = g.args.length - g.i - 1 := by
    have hh := congrArg List.length hl
    simp only [List.length_take, List.length_append, List.length_cons, List.length_nil] at hh
    omega
  have hsplit : g.args.take (g.args.length - g.i) =
      g.args.take (g.args.length - g.i - 1) ++ [g.args[g.args.length - g.i - 1]'hKlt] := by
    have hts := cmp_take_succ hKlt
    rw [show g.args.length - g.i - 1 + 1 = g.args.length - g.i from by omega] at hts
    exact hts
  obtain ⟨hasEq, hxEq⟩ := List.append_inj' (hsplit.symm.trans hl) rfl
  have hxv : x = g.args[g.args.length - g.i - 1]'hKlt := ((List.cons.inj hxEq).1).symm
  obtain ⟨hcur1, hcurw⟩ := viewE_span hok.wf2 hok.arena hv
  have hcur3 : (g.cur : Nat) + 3 ≤ g.x.img.us.length := hcurw
  obtain ⟨hfl, hxl, -, -⟩ := echild2 hok.wf hv (Or.inl rfl)
  have hf32 : f < 2 ^ 32 := ConLecheX86.F2.Prove.F7.LiveE.lt32 hok.wf2 hfl
  have hx32 : x < 2 ^ 32 := ConLecheX86.F2.Prove.F7.LiveE.lt32 hok.wf2 hxl
  have hpk : g.x.img.us.getD (g.cur + 1) 0 = BitVec.ofNat 32 f ∧ g.x.img.us.getD (g.cur + 2) 0 = BitVec.ofNat 32 x :=
    viewE_fields hok.arena hv
  dsimp only [Handle] at hcur1 hcur3 hf32 hx32 hxv
  have hcur32 : (g.cur : Nat) < 2 ^ 32 :=
    Nat.lt_of_lt_of_le (Nat.lt_of_lt_of_le (Nat.lt_add_of_pos_right (by omega)) hcur3) hws32
  have hidx2 : s.regs.rsi.toBitVec.toNat + 2 < g.x.img.us.length := by rw [hrsi]; omega
  have hidx1 : s.regs.rsi.toBitVec.toNat + 1 < g.x.img.us.length := by omega
  have hidx0 : s.regs.rsi.toBitVec.toNat < g.x.img.us.length := by omega
  have hBacc : RdOK s.regs.r15.toBitVec (4 * g.x.img.us.length) := by
    rw [h15]; exact RdOK.of_wr hka.1.2.1
  have hargv : (g.x.img.us.getD (s.regs.rsi.toBitVec.toNat + 2) 0#32).toNat = x := by
    rw [hrsi, show (0#32 : BitVec 32) = 0 from rfl, hpk.2, BitVec.toNat_ofNat]; omega
  have hfunv1 : (g.x.img.us.getD (s.regs.rsi.toBitVec.toNat + 1) 0#32).toNat = f := by
    rw [hrsi, show (0#32 : BitVec 32) = 0 from rfl, hpk.1, BitVec.toNat_ofNat]; omega
  have hfunv2 : (g.x.img.us.getD ((s.regs.rsi.toBitVec * 4#64 + 4#64).toNat / 4) 0#32).toNat = f := by
    have e : (s.regs.rsi.toBitVec * 4#64 + 4#64).toNat / 4 = s.regs.rsi.toBitVec.toNat + 1 := by
      rw [BitVec.toNat_add, BitVec.toNat_mul, hrsi]; simp only [BitVec.toNat_ofNat]; omega
    rw [e]; exact hfunv1
  have hKb : g.args.length - g.i - 1 < (g.ps ++ g.bs).length := by
    rw [List.length_append, hpsl, hbsl]; omega
  have hKm : g.args.length - g.i - 1 < (List.map (BitVec.ofNat 32) (g.ps ++ g.bs)).length := by
    rw [List.length_map]; exact hKb
  have hv32K : (g.ps ++ g.bs)[g.args.length - g.i - 1]'hKb < 2 ^ 32 := hv32 _ (List.getElem_mem hKb)
  dsimp only [Handle] at hv32K
  have hcell0 : s.regs.r13.toBitVec - 4#64 =
      bp T g a t + BitVec.ofNat 64 (32 + 4 * (g.args.length - g.i - 1)) := by
    rw [hr13]
    apply BitVec.eq_of_toNat_eq
    have hb := (bp T g a t).isLt
    simp only [BitVec.toNat_add, BitVec.toNat_sub, BitVec.toNat_ofNat]
    omega
  have hcell : bp T g a t + 32#64 + BitVec.ofNat 64 (4 * (g.args.length - g.i - 1)) =
      s.regs.r13.toBitVec - 4#64 := by
    rw [hcell0]
    apply BitVec.eq_of_toNat_eq
    have hb := (bp T g a t).isLt
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
    omega
  have hback : s.regs.r13.toBitVec - 4#64 + 4#64 = s.regs.r13.toBitVec :=
    BitVec.sub_add_cancel _ _
  have hoff13 : (s.regs.r13.toBitVec - 4#64 - bp T g a t).toNat = 32 + 4 * (g.args.length - g.i - 1) :=
    lev_off hcell0 (by omega)
  obtain ⟨hsr0, hsw0⟩ := hEF.harea.guard (slack := 40 + bsz T g a.a) (by unfold cStackSlack at hlim; omega)
  have hrd13 : RdOK (s.regs.r13.toBitVec - 4#64) 4 := RdOK.of_wr (hsw0.within (by rw [hoff13]; omega))
  have hrcxN : (s.regs.rcx.toBitVec - 1#64).toNat = g.args.length - (g.i + 1) := by
    rw [BitVec.toNat_sub]; simp only [BitVec.toNat_ofNat]
    have := s.regs.rcx.toBitVec.isLt; omega
  delta MB FrM BufM
  rw [kcells_at h15, WordList.words32_cell (bp T g a t + 32#64)
      (List.map (BitVec.ofNat 32) (g.ps ++ g.bs)) (g.args.length - g.i - 1) hKm,
    cmp_mapD hKb, hcell, hback]
  xrun hk
  ·
    have hne32 : BitVec.ofNat 32 ((g.ps ++ g.bs)[g.args.length - g.i - 1]'hKb) ≠
        g.x.img.us.getD (s.regs.rsi.toBitVec.toNat + 2) 0#32 := by
      first
        | exact beq_eq_false_iff_ne.1 (by assumption)
        | exact Ne.symm (beq_eq_false_iff_ne.1 (by assumption))
    have hdiff : (g.ps ++ g.bs)[g.args.length - g.i - 1]'hKb ≠ x := by
      intro hex
      apply hne32
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hv32K, hargv, hex]
    have hbq : (g.args == g.ps ++ g.bs) = false := by
      apply beq_eq_false_iff_ne.2
      intro he
      apply hdiff
      have hq : g.args[g.args.length - g.i - 1]? = (g.ps ++ g.bs)[g.args.length - g.i - 1]? :=
        congrArg (fun l => l[g.args.length - g.i - 1]?) he
      rw [List.getElem?_eq_getElem hKlt, List.getElem?_eq_getElem hKb] at hq
      exact (Option.some.inj hq).symm.trans hxv.symm
    xcut (.rel {g with b := false})
    · refine ⟨hBs' _ (by first | rfl | exact hdf) hkept h14s h15s, hsp, hrb, ?_, hpsl, hbsl, ?_⟩
      · show s.regs.rax.toBitVec.toNat = 0
        rw [hrax]; rfl
      · show mdl T a.a a.σ = .ok (false, g.σ)
        rw [hmd, hbq]
    · show m ⊨ MB T a t R ra g 0 (g.ps ++ g.bs)
      delta MB FrM BufM
      rw [kcells_at h15, WordList.words32_cell (bp T g a t + 32#64)
          (List.map (BitVec.ofNat 32) (g.ps ++ g.bs)) (g.args.length - g.i - 1) hKm,
        cmp_mapD hKb, hcell, hback]
      first | xsep hm | (xnormt; xsep hm)
    · first | omega | (show 3 * 2 ^ 64 < 4 * 2 ^ 64 + (g.args.length - g.i); omega)
  ·
    have hnz : (s.regs.rcx.toBitVec - 1#64 == 0#64) = false := by assumption
    have hval : (g.ps ++ g.bs)[g.args.length - g.i - 1]'hKb = x := by
      have h32 : BitVec.ofNat 32 ((g.ps ++ g.bs)[g.args.length - g.i - 1]'hKb) =
          g.x.img.us.getD (s.regs.rsi.toBitVec.toNat + 2) 0#32 := by
        first
          | assumption
          | exact (by assumption : g.x.img.us.getD (s.regs.rsi.toBitVec.toNat + 2) 0#32 =
              BitVec.ofNat 32 ((g.ps ++ g.bs)[g.args.length - g.i - 1]'hKb)).symm
      have h := congrArg BitVec.toNat h32
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hv32K, hargv] at h
      exact h
    have hnz' : g.args.length - (g.i + 1) ≠ 0 := by
      intro h0
      apply beq_eq_false_iff_ne.1 hnz
      apply BitVec.eq_of_toNat_eq
      rw [hrcxN, h0]; rfl
    xcut (.cmp {g with i := g.i + 1, cur := f})
    · refine ⟨hBs' _ (by first | rfl | exact hdf) hkept h14s h15s, hsp, hrb, hrcxN, by dsimp only; omega,
        hlenA, hcell0, ?_, hrax, hpsl, hbsl, ?_, ?_, hmd, hv32⟩
      · first | exact zx64 hfunv1 | exact zx64 hfunv2
      · show SpineAt g.σ.store f (g.args.take (g.args.length - g.i - 1))
        rw [hasEq]; exact hrest
      · intro j h1 h2
        dsimp only at h1 h2
        rcases Nat.lt_or_ge j (g.args.length - g.i - 1 + 1) with hj | hj
        · have hje : j = g.args.length - g.i - 1 := by omega
          subst hje
          rw [List.getElem?_eq_getElem hKlt, List.getElem?_eq_getElem hKb, ← hxv, hval]
        · exact hagree j (by omega) h2
    · show m ⊨ MB T a t R ra g 0 (g.ps ++ g.bs)
      delta MB FrM BufM
      rw [kcells_at h15, WordList.words32_cell (bp T g a t + 32#64)
          (List.map (BitVec.ofNat 32) (g.ps ++ g.bs)) (g.args.length - g.i - 1) hKm,
        cmp_mapD hKb, hcell, hback]
      first | xsep hm | (xnormt; xsep hm)
    · first | omega | (show 4 * 2 ^ 64 + (g.args.length - (g.i + 1)) < 4 * 2 ^ 64 + (g.args.length - g.i); omega)
  ·
    have hz : s.regs.rcx.toBitVec - 1#64 = 0#64 := by assumption
    have hval : (g.ps ++ g.bs)[g.args.length - g.i - 1]'hKb = x := by
      have h32 : BitVec.ofNat 32 ((g.ps ++ g.bs)[g.args.length - g.i - 1]'hKb) =
          g.x.img.us.getD (s.regs.rsi.toBitVec.toNat + 2) 0#32 := by
        first
          | assumption
          | exact (by assumption : g.x.img.us.getD (s.regs.rsi.toBitVec.toNat + 2) 0#32 =
              BitVec.ofNat 32 ((g.ps ++ g.bs)[g.args.length - g.i - 1]'hKb)).symm
      have h := congrArg BitVec.toNat h32
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hv32K, hargv] at h
      exact h
    have hlast : g.i + 1 = g.args.length := by
      have h := congrArg BitVec.toNat hz
      rw [hrcxN] at h
      simp only [BitVec.toNat_ofNat] at h
      omega
    have hargsEq : g.args = g.ps ++ g.bs := by
      refine cmp_list_eq (by rw [List.length_append, hpsl, hbsl]; omega) (fun j hj => ?_)
      rcases Nat.lt_or_ge j (g.args.length - g.i) with h1 | h1
      · have hje : j = g.args.length - g.i - 1 := by omega
        subst hje
        rw [List.getElem?_eq_getElem hKlt, List.getElem?_eq_getElem hKb, ← hxv, hval]
      · exact hagree j h1 hj
    have hbq : (g.args == g.ps ++ g.bs) = true := by rw [hargsEq]; exact beq_self_eq_true _
    xcut (.rel {g with b := true})
    · refine ⟨hBs' _ (by first | rfl | exact hdf) hkept h14s h15s, hsp, hrb, ?_, hpsl, hbsl, ?_⟩
      · first | rfl | decide | simp
      · show mdl T a.a a.σ = .ok (true, g.σ)
        rw [hmd, hbq]
    · show m ⊨ MB T a t R ra g 0 (g.ps ++ g.bs)
      delta MB FrM BufM
      rw [kcells_at h15, WordList.words32_cell (bp T g a t + 32#64)
          (List.map (BitVec.ofNat 32) (g.ps ++ g.bs)) (g.args.length - g.i - 1) hKm,
        cmp_mapD hKb, hcell, hback]
      first | xsep hm | (xnormt; xsep hm)
    · first | omega | (show 3 * 2 ^ 64 < 4 * 2 ^ 64 + (g.args.length - g.i); omega)

end ConLecheX86.F2.Prove.F11.StreamNested
