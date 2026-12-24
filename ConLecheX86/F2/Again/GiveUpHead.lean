import ConLecheX86.F2.Again.GiveUpMem

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech SepProp
open ConLecheX86.Check (CallArgs)
open ConLecheX86.Model ConLecheX86.Model.Store ConLecheX86.Prove.Store
open ConLecheX86.Prove.F9.ClCheck (Wof Lof)
open ConLecheX86.Prove.F9.Top (FrontGhost)
open ConLecheX86.Prove.Exit (Saved ExitCells)
open ConLecheX86.F2.Compose.Supply.HclImcMAt (MMi)
open ConLecheX86.Isa.Loose

namespace ConLecheX86.F2.Again

theorem ownsL_anyAreas (S : BitVec 64) : ∀ l : List (Nat × Nat), OwnsL (anyAreas S l) (offs S l)
  | [] => ownsL_emp
  | (_, _) :: l => (ownsL_region _ _).sep (ownsL_anyAreas S l)

/-- **What `cl_again` works on lies in the stretches.** -/
theorem owns_heads (S : BitVec 64) {vs ws sg : List (BitVec 64)} {v : BitVec 64} {us sa sl sp : List (BitVec 32)} {n : Nat} (hu : 4 * us.length ≤ 2 ^ 64) (ha : 4 * sa.length ≤ 2 ^ 64)
    (hl : 4 * sl.length ≤ 2 ^ 64) (hp : 4 * sp.length ≤ 2 ^ 64) (h1 : vs.length = 512) (h2 : ws.length = 512) :
    OwnsL (HeadMem S vs ws v us sa sl sp sg n) (offs S (headOffs n (4 * sa.length) (4 * sl.length) (4 * sp.length) (8 * sg.length) ++ [(10267656192, 4 * us.length)])) := by
  have e : HeadMem S vs ws v us sa sl sp sg n = ((S + 0#64) ↦₆₄* vs) ∗ (((S + 57737216#64) ↦₆₄* ws) ∗ (((S + 57741312#64) ↦₆₄ v) ∗ (memRegion (S + 2751463384#64) 40 ∗ (anyAreas S restartAreas ∗
      (memRegion (S + 570425344#64) n ∗ ((X86WP.Heap.pointsToWords32 (S + 4294967296#64) sa) ∗ ((X86WP.Heap.pointsToWords32 (S + 3221225472#64) sl) ∗ ((X86WP.Heap.pointsToWords32 (S + 3489660928#64) sp) ∗
        (((S + 3758096384#64) ↦₆₄* sg) ∗ (X86WP.Heap.pointsToWords32 (S + 10267656192#64) us)))))))))) := by
    unfold HeadMem
    rw [BitVec.add_zero]
    ac_rfl
  rw [e]
  have o1 := ownsL_words64 (S + 0#64) vs
  have o2 := ownsL_words64 (S + 57737216#64) ws
  rw [h1] at o1
  rw [h2] at o2
  exact o1.sep <| o2.sep <| (ownsL_word64 _ v).sep <| (ownsL_region _ 40).sep <| (ownsL_anyAreas S restartAreas).sep <| (ownsL_region _ n).sep <| (OwnsL.one (owns_words32 sa _ ha)).sep <|
    (OwnsL.one (owns_words32 sl _ hl)).sep <| (OwnsL.one (owns_words32 sp _ hp)).sep <| (ownsL_words64 _ sg).sep (OwnsL.one (owns_words32 us _ hu))

section Head
variable [XHost] {a : CallArgs} {E : (MMi a).I.G → Prop} {q : FrontGhost (MMi a).I} {ws : List (BitVec 64)} {w : Saved} {v : BitVec 64} {W : Nat → Prop} {hF : Heap} {m0 mg : DataMem}

/-- **The block's first seven words are the saved registers.** -/
theorem saved_words {S : BitVec 64} {vs : List (BitVec 64)} {F G : SepProp} (hl : vs.length = 512) (h : mg ⊨ (S ↦₆₄* vs) ∗ F) (hs : mg ⊨ ExitCells S w ∗ G) :
    vs.getD 0 0#64 = w.ersp ∧ vs.getD 1 0#64 = w.rbx ∧ vs.getD 2 0#64 = w.rbp ∧ vs.getD 3 0#64 = w.r12 ∧ vs.getD 4 0#64 = w.r13 ∧ vs.getD 5 0#64 = w.r14 ∧ vs.getD 6 0#64 = w.r15 := by
  unfold ExitCells at hs
  have get : ∀ (i : Nat) (x : BitVec 64) (R : SepProp), i < 512 → mg ⊨ ((S + BitVec.ofNat 64 (8 * i)) ↦₆₄ x) ∗ R → vs.getD i 0#64 = x := fun i x R hi hx => words_getD h (by lia) hx
  refine ⟨get 0 _ (((S + 8#64) ↦₆₄ w.rbx) ∗ ((S + 16#64) ↦₆₄ w.rbp) ∗ ((S + 24#64) ↦₆₄ w.r12) ∗ ((S + 32#64) ↦₆₄ w.r13) ∗ ((S + 40#64) ↦₆₄ w.r14) ∗ ((S + 48#64) ↦₆₄ w.r15) ∗ G) (by decide) ?_,
    get 1 _ ((S ↦₆₄ w.ersp) ∗ ((S + 16#64) ↦₆₄ w.rbp) ∗ ((S + 24#64) ↦₆₄ w.r12) ∗ ((S + 32#64) ↦₆₄ w.r13) ∗ ((S + 40#64) ↦₆₄ w.r14) ∗ ((S + 48#64) ↦₆₄ w.r15) ∗ G) (by decide) ?_,
    get 2 _ ((S ↦₆₄ w.ersp) ∗ ((S + 8#64) ↦₆₄ w.rbx) ∗ ((S + 24#64) ↦₆₄ w.r12) ∗ ((S + 32#64) ↦₆₄ w.r13) ∗ ((S + 40#64) ↦₆₄ w.r14) ∗ ((S + 48#64) ↦₆₄ w.r15) ∗ G) (by decide) ?_,
    get 3 _ ((S ↦₆₄ w.ersp) ∗ ((S + 8#64) ↦₆₄ w.rbx) ∗ ((S + 16#64) ↦₆₄ w.rbp) ∗ ((S + 32#64) ↦₆₄ w.r13) ∗ ((S + 40#64) ↦₆₄ w.r14) ∗ ((S + 48#64) ↦₆₄ w.r15) ∗ G) (by decide) ?_,
    get 4 _ ((S ↦₆₄ w.ersp) ∗ ((S + 8#64) ↦₆₄ w.rbx) ∗ ((S + 16#64) ↦₆₄ w.rbp) ∗ ((S + 24#64) ↦₆₄ w.r12) ∗ ((S + 40#64) ↦₆₄ w.r14) ∗ ((S + 48#64) ↦₆₄ w.r15) ∗ G) (by decide) ?_,
    get 5 _ ((S ↦₆₄ w.ersp) ∗ ((S + 8#64) ↦₆₄ w.rbx) ∗ ((S + 16#64) ↦₆₄ w.rbp) ∗ ((S + 24#64) ↦₆₄ w.r12) ∗ ((S + 32#64) ↦₆₄ w.r13) ∗ ((S + 48#64) ↦₆₄ w.r15) ∗ G) (by decide) ?_,
    get 6 _ ((S ↦₆₄ w.ersp) ∗ ((S + 8#64) ↦₆₄ w.rbx) ∗ ((S + 16#64) ↦₆₄ w.rbp) ∗ ((S + 24#64) ↦₆₄ w.r12) ∗ ((S + 32#64) ↦₆₄ w.r13) ∗ ((S + 40#64) ↦₆₄ w.r14) ∗ G) (by decide) ?_⟩
  case refine_1 =>
    rw [show S + BitVec.ofNat 64 (8 * 0) = S by simp]
    exact Satisfies.mono (Entails.of_eq (by ac_rfl)) hs
  all_goals exact Satisfies.mono (Entails.of_eq (by simp only [Nat.reduceMul]; ac_rfl)) hs

/-- **From the give-up to the head of `cl_again`.** -/
theorem giveUp_head (a : CallArgs) : GiveUpHead a := by
  intro E q ws w v W hF m0 mg t h hp hwr hre h14 h15 hdf
  obtain ⟨hS, hL, hal⟩ := h.nums
  have hA := hp.arena h
  obtain ⟨r, hr⟩ := h.block_state hp.bvar
  obtain ⟨f, ⟨lvs, lus, lsa, lsl, lsp, lsg⟩, hm⟩ := giveUp_mem h hp
  have hmem : (headOf a q ws w v f (exactly r)).mem = HeadMem (Wof a) f.vs ws v f.us f.sa f.sl f.sp f.sg (memoBytes (ws.getD 80 0#64)) := headMem_eq hp _
  obtain ⟨l1, l2, l3, l4⟩ := hp.lens
  have p1 : 2 ^ (imgAt a q).tapp.lg ≤ 2 ^ 29 := Nat.pow_le_pow_right (by decide) hp.tapp.2
  have p2 : 2 ^ (imgAt a q).tlam.lg ≤ 2 ^ 26 := Nat.pow_le_pow_right (by decide) hp.tlam.2
  have p3 : 2 ^ (imgAt a q).tpi.lg ≤ 2 ^ 26 := Nat.pow_le_pow_right (by decide) hp.tpi.2
  have p4 : 2 ^ (genAt a q).lg ≤ 2 ^ 26 := Nat.pow_le_pow_right (by decide) hp.tgen.2
  have hn := hp.memoLe
  obtain ⟨hX, hx1, hx2, hx3⟩ := sat_head hm
  have wr : ∀ o n, o + n ≤ Lof a → WrOK (Wof a + BitVec.ofNat 64 o) n := fun o n ho => hwr.sub o n ho
  have hu : 4 * (imgAt a q).us.length ≤ 2 ^ 64 := by lia
  have hib : ws.getD 115 0#64 = Wof a + BitVec.ofNat 64 570425344 := hp.memo
  have eib : (ws.getD 115 0#64).toNat = (Wof a).toNat + 570425344 := by rw [hib, BitVec.toNat_add, BitVec.toNat_ofNat]; lia
  have etop : ConLecheX86.F2.Prove.F9.ClCheck.ELM.top a = Wof a + 2751463424#64 := hp.top
  have etopn : (ConLecheX86.F2.Prove.F9.ClCheck.ELM.top a).toNat = (Wof a).toNat + 2751463424 := by rw [etop, BitVec.toNat_add, BitVec.toNat_ofNat]; lia
  have hwf := hp.imgs.1.wf2
  have hcap := hp.imgs.1.arena.len
  have hsame : SameBut (storeAt a q) (storeAt a q).top (imgAt a q).us f.us := by
    refine hp.same f.us lus (Satisfies.mono ?_ hm)
    rw [hp.base]
    unfold HeadMem
    refine entails_trans (Entails.of_eq (by ac_rfl : _ = X86WP.Heap.pointsToWords32 (Wof a + 10267656192#64) f.us ∗ ((Wof a ↦₆₄* f.vs) ∗ ((Wof a + 57737216#64) ↦₆₄* ws) ∗ ((Wof a + 57741312#64) ↦₆₄ v) ∗
      memRegion (Wof a + 2751463384#64) 40 ∗ (anyAreas (Wof a) restartAreas ∗ memRegion (Wof a + 570425344#64) (memoBytes (ws.getD 80 0#64)) ∗ ((X86WP.Heap.pointsToWords32 (Wof a + 4294967296#64) f.sa) ∗
      (X86WP.Heap.pointsToWords32 (Wof a + 3221225472#64) f.sl) ∗ (X86WP.Heap.pointsToWords32 (Wof a + 3489660928#64) f.sp)) ∗ ((Wof a + 3758096384#64) ↦₆₄* f.sg)) ∗ anyHeap))) ?_
    exact sepConj_mono_right (entails_anyHeap _)
  have hsv : mg ⊨ (Wof a ↦₆₄* f.vs) ∗ anyHeap := by
    refine Satisfies.mono ?_ hm
    unfold HeadMem
    refine entails_trans (Entails.of_eq (sepConj_assoc _ _ _)) (sepConj_mono_right (entails_anyHeap _))
  obtain ⟨s0, s1, s2, s3, s4, s5, s6⟩ := saved_words lvs hsv h.saved
  refine ⟨f, exactly r, hX, ⟨?_, ?_, lvs, s0, s1, s2, s3, s4, s5, s6, h.wtop, ?_, ?_, ?_, ?_, hre, hdf⟩, by rw [hmem]; exact hx1, hx2, fun x hx => ?_, by rw [hmem]; exact hx3, r, rfl⟩
  ·
    refine ⟨h14, h15, h.len, rfl, rfl, hr, ?_, ?_, rfl, rfl, hp.memo64, hp.memoPos, ?_, ?_, hp.imgs, hp.zero, hp.tiled, ?_, ?_, hp.marks, hp.halves, hsame, rfl, rfl,
      ⟨rfl, rfl, rfl, rfl, lsa⟩, ⟨rfl, rfl, rfl, rfl, lsl⟩, ⟨rfl, rfl, rfl, rfl, lsp⟩, ⟨rfl, rfl, rfl, rfl, lsg⟩⟩
    · show (Wof a).toNat % 8 = 0; lia
    · show (Wof a).toNat + 10267656192 ≤ 2 ^ 64; lia
    · show (ws.getD 115 0#64).toNat % 8 = 0; lia
    · show (ws.getD 115 0#64).toNat + memoBytes (ws.getD 80 0#64) ≤ 2 ^ 64; lia
    · show (storeAt a q).top ≤ (imgAt a q).us.length; rw [hcap]; exact hwf.top_le
    · show (imgAt a q).us.length ≤ 2 ^ 32; rw [hcap]; exact hwf.cap_le
  ·
    have w0 : WrOK (Wof a) 4096 := by have := wr 0 4096 (by lia); rwa [show Wof a + BitVec.ofNat 64 0 = Wof a by simp] at this
    refine ⟨w0, RdOK.of_wr (wr 57737216 4096 (by lia)), fun p hp' => wr p.1 p.2 ?_, ?_, ⟨w0, ?_, ?_, ?_, ?_⟩, ?_⟩
    · have := headMax_in p (List.mem_append_right _ (List.mem_append_left _ hp'))
      lia
    · show WrOK (ws.getD 115 0#64) (memoBytes (ws.getD 80 0#64))
      rw [hib]; exact wr 570425344 _ (by lia)
    · show WrOK (ConLecheX86.F2.Prove.F9.ClCheck.ELM.B a) (4 * (imgAt a q).us.length)
      rw [hp.base]; exact wr 10267656192 _ hA
    · show WrOK (imgAt a q).tapp.base (4 * 2 ^ (imgAt a q).tapp.lg)
      rw [hp.tapp.1]; exact wr 4294967296 _ (by lia)
    · show WrOK (imgAt a q).tlam.base (4 * 2 ^ (imgAt a q).tlam.lg)
      rw [hp.tlam.1]; exact wr 3221225472 _ (by lia)
    · show WrOK (imgAt a q).tpi.base (4 * 2 ^ (imgAt a q).tpi.lg)
      rw [hp.tpi.1]; exact wr 3489660928 _ (by lia)
    · show WrOK (genAt a q).base (8 * 2 ^ (genAt a q).lg)
      rw [hp.tgen.1]; exact wr 3758096384 _ (by lia)
  · show (ConLecheX86.F2.Prove.F9.ClCheck.ELM.top a).toNat % 16 = 0; lia
  · show 40 ≤ (ConLecheX86.F2.Prove.F9.ClCheck.ELM.top a).toNat; lia
  · show WrOK (ConLecheX86.F2.Prove.F9.ClCheck.ELM.top a - 40#64) 40
    rw [show ConLecheX86.F2.Prove.F9.ClCheck.ELM.top a - 40#64 = Wof a + BitVec.ofNat 64 2751463384 by rw [etop]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)]
    exact wr 2751463384 40 (by lia)
  · exact wr 57741312 8 (by lia)
  ·
    obtain ⟨-, hins⟩ := heads_beside hp.shrunk hA
    have ho := owns_heads (Wof a) (v := v) (n := memoBytes (ws.getD 80 0#64)) (us := f.us) (sa := f.sa) (sl := f.sl) (sp := f.sp) (sg := f.sg) (by rw [lus]; exact hu) (by lia) (by lia) (by lia)
      lvs h.len
    rw [lus, lsa, lsl, lsp, lsg] at ho
    exact in_off hS hins (((ho hX hx1).1 x).mpr hx)

end Head

end ConLecheX86.F2.Again
