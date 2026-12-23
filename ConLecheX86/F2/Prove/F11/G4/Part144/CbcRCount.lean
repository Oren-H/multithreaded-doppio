import ConLecheX86.F2.Prove.F11.G4.Part144.CbcCuts
import ConLecheX86.F2.Prove.Env.Base
import ConLecheX86.F2.Prove.Env.Contracts
import ConLecheX86.F2.Prove.Env.Step
import ConLecheX86.F2.Prove.Env.View
import ConLecheX86.F2.Prove.F11.DreadSpec
import ConLecheX86.F2.Prove.F11.FamForm
import ConLecheX86.F2.Prove.F11.G4.Calls
import ConLecheX86.F2.Prove.F11.G4.P4BlockSpec
import ConLecheX86.F2.Prove.F11.G4.P4Spec
import ConLecheX86.F2.Prove.F11.G4Callees
import ConLecheX86.F2.Prove.F11.G4T.ACallees
import ConLecheX86.F2.Prove.F11.G4T.NSpec
import ConLecheX86.F2.Prove.F11.KCallees
import ConLecheX86.F2.Prove.F11.LeafForm
import ConLecheX86.F2.Prove.F11.Nest.Contracts
import ConLecheX86.F2.Prove.F11.Nest.EForm
import ConLecheX86.F2.Prove.F11.ReplacePure
import ConLecheX86.F2.Prove.F11.StreamClosed
import ConLecheX86.F2.Prove.F11.StreamClosedCode
import ConLecheX86.F2.Prove.F11.StreamForm
import ConLecheX86.F2.Prove.F11.Tier
import ConLecheX86.F2.Prove.F11.TierCall
import ConLecheX86.F2.Prove.F11.TierKeep
import ConLecheX86.F2.Prove.F11.TierPos
import ConLecheX86.F2.Prove.F11.View
import ConLecheX86.F2.Prove.F7.EnvKView
import ConLecheX86.F2.Prove.F7.KArm
import ConLecheX86.F2.Prove.F7.KCall
import ConLecheX86.F2.Prove.F7.KFacts
import ConLecheX86.F2.Prove.F7.KOut
import ConLecheX86.F2.Prove.F7.Knot
import ConLecheX86.F2.Prove.F7.OffCycle
import ConLecheX86.F2.Prove.Store.BvarView
import ConLecheX86.F2.Prove.Store.GenView
import ConLecheX86.F2.Prove.Store.MakerC
import ConLecheX86.F2.Prove.F11.Tbl.SpbCuts
import ConLecheX86.F2.Gen.OpenIf

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Model.Ind ConLecheX86.Prove.Store
open_if_ns ConLecheX86.Prove.F7
open_if_ns ConLecheX86.F2.Prove.Store ConLecheX86.F2.Prove.F7

namespace ConLecheX86.F2.Prove.F11.G4.Part144.Cbc
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F11 ConLecheX86.Prove.F11.G4 ConLecheX86.Prove.F11.G4.Part144 ConLecheX86.Prove.F11.G4.Part144.Cbc

open_if_ns ConLecheX86.F2.Prove.F11
open_if_ns ConLecheX86.Prove.F11.G4.P4
open_if_ns ConLecheX86.F2.Prove.F11.G4.P4

/-! ## The MS array's words: one 8-word TMAJ at a time -/

/-- The words of the first `i` TMAJ records, when every record has its 8 words. -/
theorem flatten_take_len (tms : List (List (BitVec 64)))
    (h8 : ∀ j, j < tms.length → (tms.getD j []).length = 8) :
    ∀ i, i ≤ tms.length → ((tms.take i).flatten).length = 8 * i := by
  intro i
  induction i with
  | zero => simp
  | succ n ih =>
    intro hn
    have hnl : n < tms.length := by omega
    have hgd : tms[n] = tms.getD n [] := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hnl]; rfl
    rw [List.take_add_one, List.getElem?_eq_getElem hnl]
    show ((tms.take n ++ [tms[n]]).flatten).length = _
    rw [List.flatten_append, List.length_append, ih (by omega), List.flatten_cons, List.flatten_nil,
      List.append_nil, hgd, h8 n hnl]
    omega

/-- The MS array's words are the records done and the records left. -/
theorem flatten_split (tms : List (List (BitVec 64))) (i : Nat) :
    tms.flatten = (tms.take i).flatten ++ (tms.drop i).flatten := by
  rw [← List.flatten_append, List.take_append_drop]

theorem flatten_drop_cons (tms : List (List (BitVec 64))) {i : Nat} (hi : i < tms.length) :
    (tms.drop i).flatten = tms.getD i [] ++ (tms.drop (i + 1)).flatten := by
  have hgd : tms[i] = tms.getD i [] := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]; rfl
  rw [List.drop_eq_getElem_cons hi, List.flatten_cons, hgd]

/-- **The MS array at the cursor**: the records done at `O`, the records left at `O + 64 i`, are the whole
array (every record 8 words). -/
theorem tms_join [XHost] (O : BitVec 64) (tms : List (List (BitVec 64)))
    (h8 : ∀ j, j < tms.length → (tms.getD j []).length = 8) (i : Nat) (hi : i ≤ tms.length) :
    ((O ↦₆₄* (tms.take i).flatten) ∗
      ((O + BitVec.ofNat 64 (64 * i)) ↦₆₄* (tms.drop i).flatten)) = (O ↦₆₄* tms.flatten) := by
  conv => rhs; rw [flatten_split tms i]
  rw [WordList.words_append, flatten_take_len tms h8 i hi, show 8 * (8 * i) = 64 * i by omega]

/-- The third word of a record, as the stepper leaves it: the cell at `w + 16`, the two words before it
and the words from `w + 24` on, folded back into one array. -/
theorem words_cell2 [XHost] (w : BitVec 64) (xs : List (BitVec 64)) (h : 2 < xs.length) :
    (((w + 16#64) ↦₆₄ xs.getD 2 0#64) ∗ ((w ↦₆₄* xs.take 2) ∗ ((w + 24#64) ↦₆₄* xs.drop 3)))
      = (w ↦₆₄* xs) := by
  have h16 : w + BitVec.ofNat 64 (8 * 2) = w + 16#64 := rfl
  have haddr : w + 16#64 + 8#64 = w + 24#64 := by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
    omega
  rw [← haddr, ← h16]
  exact (WordList.words_cell w xs 2 h).symm

variable (T : TierI) [XHost]

/-- **The count region**: one TMAJ of the MS array — its `TMAJ_MEMBER` compared with `t`; at the end of the
array the count must be exactly one, else a rejection. -/
theorem r_count_gen {k : Nat} (hk : XInfixAt code k) (L : ConLecheX86.F2.Prove.F11.Leaf.EnvLink T.V) (nd : Nat)
    (a : IArgs T CbA) (R : SepProp) (ra : Int64) (t : MachineData) (g : MGh T)
    (P : Cut T → MachineData → Prop)
    (hdown : ∀ s, P (.count g) s → (cuts T L nd a R ra t).pre (.count g) s)
    (Ex : Prop) (hdownE : ∀ s, P (.count g) s → Ex)
    (hup_member : ∀ s, Ex →
      (cuts T L nd a R ra t).pre (.member { g with t := g.t + 1, i := 0, cnt := 0 }) s →
      P (.member { g with t := g.t + 1, i := 0, cnt := 0 }) s)
    (hup_count : ∀ (i' c' : Nat) s, Ex →
      (cuts T L nd a R ra t).pre (.count { g with i := i', cnt := c' }) s →
      P (.count { g with i := i', cnt := c' }) s)
    (post : MachineState → Prop)
    (hend : ∀ {st : MachineData} {pc : Int64}, ConLecheX86.Prove.Exit.GiveUp pc →
      st.regs.r14 = t.regs.r14 → st.regs.r15 = t.regs.r15 → st.df = false → Kept t st →
      st.dmem ⊨ anyHeap ∗ R → post ⟨st, pc⟩) :
    ({ cuts T L nd a R ra t with pre := P }).Region post (.count g) := by
  xenter hk
  have hEx := hdownE _ hpre
  replace hpre := hdown _ hpre
  obtain ⟨⟨hbase, hmaj, hmsl, htmsl, htmok, hkl, hcls, hpk, htk, hbelow, hrbx, hrbp, hOle, hOend⟩,
    hlt, hile, hcnt, hrcx, hrdx, hr8⟩ := hpre
  obtain ⟨htsp, h14e, h15e, hdf, hkept, hS, hB, ⟨s0, hs0, hargs, hacc⟩, hal, hrep, hgeo, hka, hext,
    hφ, hext_pk, hrt, hroom⟩ := hbase
  have hBIG : BIG = 8589934600 := rfl
  xrun hk
  case ht =>
    xend
    refine hend ConLecheX86.Prove.Exit.GiveUp.reject h14e h15e hdf hkept ?_
    have h1 := any_frame hm
    repeat (replace h1 := any_absorb h1)
    exact h1
  case ht.h.hf.h =>
    rename_i hz hone
    have hiN : g.i = g.ms.length := by
      have : s.regs.rdx.toBitVec.toNat = 0 := by rw [hz]; rfl
      omega
    have hcnt1 : CbcM.countMem g.ms g.t = 1 := by
      have h1 : s.regs.r8.toBitVec.toNat = 1 := by rw [hone]; rfl
      rw [hiN, List.take_length] at hcnt
      omega
    xcut (.member { g with t := g.t + 1, i := 0, cnt := 0 })
    · refine hup_member _ hEx ?_
      dsimp only [cuts]
      refine ⟨⟨⟨htsp, h14e, h15e, hdf, hkept, hS, hB, ⟨s0, hs0, hargs, hacc⟩, hal, hrep, hgeo, hka,
        hext, hφ, hext_pk, hrt, hroom⟩, hmaj, hmsl, htmsl, htmok, hkl, hcls, hpk, ?_, ?_, hrbx, ?_, hOle,
        hOend⟩, rfl, rfl⟩
      · show g.t + 1 ≤ a.a.p.k
        omega
      · show ∀ t', t' < g.t + 1 → CbcM.countMem g.ms t' = 1
        intro t' ht'
        rcases Nat.lt_or_ge t' g.t with h | h
        · exact hbelow t' h
        · rw [show t' = g.t by omega]; exact hcnt1
      · show (s.regs.rbp.toBitVec + 1#64).toNat = g.t + 1
        rw [BitVec.toNat_add]
        simp only [BitVec.toNat_ofNat]
        omega
    ·
      exact hm
    · show (a.a.p.k - (g.t + 1)) * BIG + (BIG - 1) < (a.a.p.k - g.t) * BIG + (g.ms.length - g.i)
      rw [hBIG, hiN]
      omega
  case h.hf =>
    rename_i hnz
    have hdxne : (s.regs.rdx.toBitVec == 0#64) = false := hnz
    have hpos : 0 < s.regs.rdx.toBitVec.toNat := by
      rcases Nat.eq_zero_or_pos s.regs.rdx.toBitVec.toNat with h | h
      · exact absurd (BitVec.eq_of_toNat_eq (by simpa using h)) (beq_eq_false_iff_ne.1 hdxne)
      · exact h
    have hims : g.i < g.ms.length := by omega
    have hitms : g.i < g.tms.length := by omega
    have h8 : ∀ j, j < g.tms.length → (g.tms.getD j []).length = 8 := fun j hj =>
      (htmok j (by omega)).len
    have hdrop := flatten_drop_cons g.tms hitms
    have hcurlen : (g.tms.getD g.i [] ++ (g.tms.drop (g.i + 1)).flatten).length
        = 8 + ((g.tms.drop (g.i + 1)).flatten).length := by
      rw [List.length_append, h8 g.i hitms]
    have hrl : g.rt.toNat ≤ a.rl.toNat := hroom.le2
    have hwr : WrOK a.rt (a.rl.toNat - a.rt.toNat) := hacc.2.1.2.2.2
    have hrcxN : s.regs.rcx.toBitVec.toNat = g.O.toNat + 64 * g.i := by
      rw [hrcx, BitVec.toNat_add, BitVec.toNat_ofNat]
      have := a.rl.isLt
      omega
    have hrd : RdOK s.regs.rcx.toBitVec 64 := by
      refine RdOK.within_wr hwr ?_
      have hsub : (s.regs.rcx.toBitVec - a.rt).toNat = s.regs.rcx.toBitVec.toNat - a.rt.toNat := by
        rw [BitVec.toNat_sub]
        have := a.rl.isLt
        omega
      rw [hsub]
      omega
    have hlen8 : (g.tms.getD g.i []).length = 8 := h8 g.i hitms
    have hlen8' : (g.tms[g.i]?.getD ([] : List (BitVec 64))).length = 8 := by
      rw [← List.getD_eq_getElem?_getD]; exact hlen8
    have hw2 : (g.tms.getD g.i [] ++ (List.drop (g.i + 1) g.tms).flatten).getD 2 0#64
        = (g.tms.getD g.i []).getD 2 0#64 := by
      rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
        List.getElem?_append_left (by omega), List.getD_eq_getElem?_getD]
    have hN : (BitVec.setWidth 64 (BitVec.setWidth 32 ((g.tms.getD g.i []).getD 2 0#64))).toNat
        = (BitVec.setWidth 32 ((g.tms.getD g.i []).getD 2 0#64)).toNat := by
      rw [BitVec.toNat_setWidth]
      exact Nat.mod_eq_of_lt (Nat.lt_trans (BitVec.isLt _) (by decide))
    have hiff : (BitVec.setWidth 64 (BitVec.setWidth 32
          ((g.tms.getD g.i [] ++ (List.drop (g.i + 1) g.tms).flatten).getD 2 0#64))
            = s.regs.rbp.toBitVec) ↔ (g.ms[g.i]'hims).member = some g.t := by
      have hmm := (htmok g.i hims).member
      simp only [TmMember, lo32] at hmm
      rw [hw2]
      constructor
      · intro h
        have h1 : (BitVec.setWidth 32 ((g.tms.getD g.i []).getD 2 0#64)).toNat = g.t := by
          rw [← hN, h]; exact hrbp
        cases hmb : (g.ms[g.i]'hims).member with
        | none =>
          exfalso
          rw [hmb] at hmm
          rw [hmm] at h1
          have h2 : (4294967295 : Nat) = g.t := h1
          omega
        | some j =>
          rw [hmb] at hmm
          rw [hmm.2] at h1
          rw [h1]
      · intro h
        have hmm' := hmm
        rw [h] at hmm'
        apply BitVec.eq_of_toNat_eq
        rw [hN, hmm'.2, hrbp]
    simp only [CMem, MMade]
    rw [← tms_join g.O g.tms h8 g.i (by omega), ← hrcx, hdrop,
      WordList.words_cell s.regs.rcx.toBitVec
        (g.tms.getD g.i [] ++ (List.drop (g.i + 1) g.tms).flatten) 2 (by omega),
      show BitVec.ofNat 64 (8 * 2) = 16#64 from rfl]
    have hrcx' : s.regs.rcx.toBitVec + 64#64 = g.O + BitVec.ofNat 64 (64 * (g.i + 1)) := by
      rw [hrcx, BitVec.add_assoc]
      congr 1
      apply BitVec.eq_of_toNat_eq
      simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
      omega
    have hrdx' : (s.regs.rdx.toBitVec - 1#64).toNat = g.ms.length - (g.i + 1) := by
      rw [BitVec.toNat_sub]
      simp only [BitVec.toNat_ofNat]
      have := s.regs.rdx.toBitVec.isLt
      omega
    have hcntle : g.cnt ≤ g.ms.length := by
      rw [hcnt]
      refine Nat.le_trans (List.length_filter_le _ _) ?_
      rw [List.length_take]
      omega
    xrun hk
    ·
      rename_i hcmp
      have hne : (g.ms[g.i]'hims).member ≠ some g.t := fun h =>
        absurd (hiff.mpr h) (by simpa using hcmp)
      xcut (.count { g with i := g.i + 1 })
      · refine hup_count _ _ _ hEx ?_
        dsimp only [cuts]
        refine ⟨⟨⟨htsp, h14e, h15e, hdf, hkept, hS, hB, ⟨s0, hs0, hargs, hacc⟩, hal, hrep, hgeo,
          hka, hext, hφ, hext_pk, hrt, hroom⟩, hmaj, hmsl, htmsl, htmok, hkl, hcls, hpk, htk, hbelow, hrbx,
          hrbp, hOle, hOend⟩, hlt, by omega, ?_, hrcx', hrdx', ?_⟩
        · show g.cnt = CbcM.countMem (List.take (g.i + 1) g.ms) g.t
          rw [CbcM.countMem_take_succ g.ms hims g.t, if_neg hne, hcnt, Nat.add_zero]
        · show s.regs.r8.toBitVec.toNat = g.cnt
          exact hr8
      · rw [words_cell2 s.regs.rcx.toBitVec _ (by omega), ← hdrop, hrcx,
          tms_join g.O g.tms h8 g.i (by omega)] at hm
        exact hm
      · show (a.a.p.k - g.t) * BIG + (g.ms.length - (g.i + 1)) <
          (a.a.p.k - g.t) * BIG + (g.ms.length - g.i)
        omega
    ·
      rename_i hcmp
      have heq : (g.ms[g.i]'hims).member = some g.t := hiff.mp hcmp
      xcut (.count { g with i := g.i + 1, cnt := g.cnt + 1 })
      · refine hup_count _ _ _ hEx ?_
        dsimp only [cuts]
        refine ⟨⟨⟨htsp, h14e, h15e, hdf, hkept, hS, hB, ⟨s0, hs0, hargs, hacc⟩, hal, hrep, hgeo,
          hka, hext, hφ, hext_pk, hrt, hroom⟩, hmaj, hmsl, htmsl, htmok, hkl, hcls, hpk, htk, hbelow, hrbx,
          hrbp, hOle, hOend⟩, hlt, by omega, ?_, hrcx', hrdx', ?_⟩
        · show g.cnt + 1 = CbcM.countMem (List.take (g.i + 1) g.ms) g.t
          rw [CbcM.countMem_take_succ g.ms hims g.t, if_pos heq, hcnt]
        · show (s.regs.r8.toBitVec + 1#64).toNat = g.cnt + 1
          rw [BitVec.toNat_add]
          simp only [BitVec.toNat_ofNat]
          omega
      · rw [words_cell2 s.regs.rcx.toBitVec _ (by omega), ← hdrop, hrcx,
          tms_join g.O g.tms h8 g.i (by omega)] at hm
        exact hm
      · show (a.a.p.k - g.t) * BIG + (g.ms.length - (g.i + 1)) <
          (a.a.p.k - g.t) * BIG + (g.ms.length - g.i)
        omega

end ConLecheX86.F2.Prove.F11.G4.Part144.Cbc
