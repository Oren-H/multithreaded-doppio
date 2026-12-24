import ConLecheX86.F2.Prove.F11.Drv.ReduceMembersBase
import ConLecheX86.F2.Prove.F11.KCallO
import ConLecheX86.F2.Prove.Env.Contracts
import ConLecheX86.F2.Prove.Env.View
import ConLecheX86.F2.Prove.F11.Drv.ReduceMembersCode
import ConLecheX86.F2.Prove.F11.Drv.ReduceMembersSpec
import ConLecheX86.F2.Prove.F11.FamForm
import ConLecheX86.F2.Prove.F11.G2.Forms
import ConLecheX86.F2.Prove.F11.G4Callees
import ConLecheX86.F2.Prove.F11.KCallees
import ConLecheX86.F2.Prove.F11.LeafForm
import ConLecheX86.F2.Prove.F11.Nest.EForm
import ConLecheX86.F2.Prove.F11.StreamForm
import ConLecheX86.F2.Prove.F11.Tier
import ConLecheX86.F2.Prove.F11.TierCall
import ConLecheX86.F2.Prove.F11.TierKeep
import ConLecheX86.F2.Prove.F11.View
import ConLecheX86.F2.Prove.F11.WalkArena
import ConLecheX86.F2.Prove.F7.KArm
import ConLecheX86.F2.Prove.F7.KCall
import ConLecheX86.F2.Prove.F7.KFacts
import ConLecheX86.F2.Prove.F7.KOut
import ConLecheX86.F2.Prove.F7.Knot
import ConLecheX86.F2.Prove.F7.OffCycle
import ConLecheX86.F2.Store.Store2
import ConLecheX86.F2.Gen.OpenIf

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Model.Ind ConLecheX86.Prove.Store
open_if_ns ConLecheX86.Prove.F7
open ConLecheX86.Prove.F11
open_if_ns ConLecheX86.F2.Prove.F7 ConLecheX86.F2.Prove.F11

namespace ConLecheX86.F2.Prove.F11.Drv.ReduceMembers
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F11.Drv ConLecheX86.Prove.F11.Drv.ReduceMembers

/-! ## The call rule of `xa (rmCO ..) p` -/

section CallX

variable (V : ConLecheX86.F2.Prove.F7.KView) [XHost]

theorem wpS_callKOx {aw : Width} {tgt : RelRegOrMem} {rest : Program} {Q : MachineData → Prop}
    {E : Int64 → MachineData → Prop} {s : MachineData} {P F : SepProp} {f : Int64}
    {β γ : Type} {sig : KSigO β γ} {m : β → EnvV → Bool → RM γ} {n : Nat} {p : KArgs V β → MachineData → Prop}
    (htgt : ∀ mm, SepProp.Satisfies P mm → ∀ pr, @TargetIs _ (.mk aw) tgt { s with dmem := mm } pr f.toBitVec)
    (hc : (Leaf.xa (rmCO V sig m n) p).Meets 0 f) (y : KArgs V β)
    (hmem : P ⊢ KAt V y y.x y.φ (sig.xcells y.a) s.regs.rsp.toBitVec (sig.inc y.a ∗ F))
    (h14 : s.regs.r14.toBitVec = y.S) (h15 : s.regs.r15.toBitVec = y.B)
    (hregs : sig.regs y.σ y.a (callEntry s 0).noMem) (hp : p y (callEntry s 0).noMem)
    (hrep : KRep V y.fe y.x y.σ) (hn : y.φ ≤ n) (htop : y.φ ≤ fuelTop)
    (hlo : y.lo.toNat + cStackSlack ≤ y.lim.toNat)
    (hneed : y.lo.toNat + sig.need + 8 ≤ s.regs.rsp.toBitVec.toNat)
    (hacc : KAcc V y.S y.B y.x) (hxacc : sig.xacc y.a) (hiacc : sig.incAcc y.a)
    (harea : StackArea y.lo (s.regs.rsp.toBitVec - 8#64))
    (hal : s.regs.rsp.toBitVec.toNat % 16 = 0) (hdf : s.df = false)
    (hret : ∀ (s' : MachineData) (v : γ) (σ' : RState) (x' : KImg V) (φ' : Nat),
      m y.a y.fe y.e y.σ = .ok (v, σ') → sig.res v σ' (afterCall s s').noMem → KRep V y.fe x' σ' →
      KGeom V y.x x' → y.σ.store.Ext σ'.store → φ' ≤ y.φ → ConLecheX86.F2.Prove.F7.KPadsKept y.σ.store σ'.store y.x.img x'.img →
      wpS rest Q E (afterCall s s')
        (SepProp.Satisfies (KAt V y x' φ' (sig.xcells y.a) s.regs.rsp.toBitVec
          (sig.outc y.a v (afterCall s s').noMem ∗ F))))
    (hend : ∀ (ra a' : Int64) (s' : MachineData),
      ConLecheX86.Prove.Exit.GiveUpAt (callEntry s ra).noMem a' s'.noMem →
      (s'.dmem ⊨ SepProp.anyHeap ∗ F) → E a' s') :
    wpS (.instr (.regular aw .W64 (.call tgt)) :: rest) Q E s (SepProp.Satisfies P) := by
  have hsp := F7.callEntry_rsp s 0
  have hrl := s.regs.rsp.toBitVec.isLt
  have hsub : (s.regs.rsp.toBitVec - 8#64).toNat = s.regs.rsp.toBitVec.toNat - 8 := by
    simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; lia
  have hsplit : memRegion y.lo (s.regs.rsp.toBitVec.toNat - y.lo.toNat) =
      memRegion (s.regs.rsp.toBitVec - 8#64) 8 ∗
        memRegion y.lo ((s.regs.rsp.toBitVec - 8#64).toNat - y.lo.toNat) := by
    rw [memRegion_split_below (n := 8) (by lia), hsub]
  refine wpS_callR' htgt hc (x := y) (F := F) (D := 8) (by lia) (by decide) ?_ hal hdf ?_ ?_ ?_ ?_ ?_
  ·
    refine SepProp.entails_trans hmem ?_
    show _ ⊢ memRegion (s.regs.rsp.toBitVec - BitVec.ofNat 64 8) 8 ∗
      (((KCells V y.S y.B y.x ∗ KnotWords y.S y.lim y.φ y.e ∗ sig.xcells y.a ∗
        memRegion y.lo ((s.regs.rsp.toBitVec - 8#64).toNat - y.lo.toNat)) ∗ sig.inc y.a) ∗ F)
    simp only [ConLecheX86.F2.Prove.F7.KAt]
    rw [hsplit]
    xent
  ·
    refine ⟨⟨?_, ?_, hregs, hrep, hn, htop, hlo, ?_⟩, hp⟩
    · rw [F7.callEntry_r14]; exact h14
    · rw [F7.callEntry_r15]; exact h15
    · rw [hsp, hsub]; lia
  ·
    intro s' _
    intro mm hmm
    obtain ⟨hh, hh1, hh2⟩ := hmm
    delta Leaf.xa rmCO at hh1
    simp only [sepExists_sepConj_left, sepExists_sepConj_right] at hh1
    obtain ⟨v, σ', x', φ', hh1⟩ := hh1
    dsimp only at hh1
    rw [sepConj_assoc (⌜_⌝), sepConj_pure_left_comm, pure_sepConj] at hh1
    obtain ⟨⟨hm, hres, hrep', hgeom, hext, hφ, hext_pk⟩, hh1⟩ := hh1
    refine hret s' v σ' x' φ' hm hres hrep' hgeom hext hφ hext_pk mm ⟨hh, ?_, hh2⟩
    have e : (callEntry s 0).regs.rsp.toBitVec = s.regs.rsp.toBitVec - 8#64 := hsp
    rw [e] at hh1
    refine (show _ ⊢ _ from ?_) hh hh1
    simp only [ConLecheX86.F2.Prove.F7.KAt, Reg64s.get64]
    rw [hsplit]
    xent
  ·
    intro ra a' s' hg hm'
    exact hend ra a' s' hg hm'
  ·
    refine ⟨⟨hacc, hxacc, ?_⟩, hiacc⟩
    rw [hsp]; exact harea
  ·
    show StackAt 0 (s.regs.rsp.toBitVec - 8#64)
    exact StackArea.guard (slack := 0) harea (by have := harea.1; lia)

end CallX

/-- `xcallKx hc with y (frame := f)`: a call to a function in the form `xa (rmCO ..) p` (`wpS_callKOx`), the ghost
`y`, the frame hole `?f`; the goals left are `wpS_callKOx`'s, named by its hypotheses. -/
syntax "xcallKx " term:max " with " term:max " (" &"frame" " := " ident ")" : tactic
macro_rules
  | `(tactic| xcallKx $h with $y (frame := $f)) =>
    `(tactic| refine ConLecheX86.F2.Prove.F11.Drv.ReduceMembers.wpS_callKOx _ (F := ?$f:ident) (by xtgt) $h $y ?hmem
      ?h14 ?h15 ?hregs ?hp ?hrep ?hn ?htop ?hlo ?hneed ?hacc ?hxacc ?hiacc ?harea ?hal ?hdf ?hret ?hend)

/-! ## Handles, tags, pins -/

/-- A live level node lies below `2^32`: `movl` keeps it. -/
theorem liveL_lt32 {st : Store} {h : Handle} (hwf : st.WF2) (hl : Leaf.LiveL st h) : h < 2 ^ 32 := by
  obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp hl
  exact (handle_bounds hwf.toWF (ConLecheX86.Link.node?_of_viewL hv)).2

/-- The tag byte of a sort node. -/
theorem tag_sort {w : NodeE} (h : tagOf (.e w) = 3) : ∃ u, w = .sort u := by
  cases w <;> simp [ConLecheX86.Prove.Store.tagOf] at h ⊢

/-- A node whose tag byte is not a sort's is not a sort. -/
theorem tag_not_sort {w : NodeE} (h : tagOf (.e w) ≠ 3) : tagV w ≠ .sort := by
  cases w <;> simp [ConLecheX86.Prove.Store.tagOf, tagV] at h ⊢

/-- No pin matches. -/
theorem not_pinned {n a1 a2 a3 a4 a5 a6 a7 : Nat} (h1 : n ≠ a1) (h2 : n ≠ a2) (h3 : n ≠ a3) (h4 : n ≠ a4)
    (h5 : n ≠ a5) (h6 : n ≠ a6) (h7 : n ≠ a7) : [a1, a2, a3, a4, a5, a6, a7].contains n = false := by
  simp [h1, h2, h3, h4, h5, h6, h7]

/-! ## The MS words -/

theorem getD_drop64 (l : List (BitVec 64)) (n j : Nat) : (l.drop n).getD j 0#64 = l.getD (n + j) 0#64 := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_drop]

theorem drop_set0 (l : List (BitVec 64)) (w : BitVec 64) : (l.set 0 w).drop 5 = l.drop 5 := by
  cases l <;> rfl

theorem set0_self (l : List (BitVec 64)) : l.set 0 (l.getD 0 0#64) = l := by
  cases l <;> rfl

/-- The next member's five words leave the rest of the array for the copy's done part. -/
theorem dn_mem (b r : BitVec 64) (dn L : List (BitVec 64)) (hr : r = b + BitVec.ofNat 64 (8 * dn.length))
    (hl : 5 ≤ L.length) :
    ((b ↦₆₄* dn) ∗ (r ↦₆₄* L)) = ((b ↦₆₄* (dn ++ L.take 5)) ∗ ((r + 40#64) ↦₆₄* L.drop 5)) := by
  conv => lhs; rw [← List.take_append_drop 5 L]
  rw [WordList.words_append r (L.take 5) (L.drop 5), WordList.words_append b dn (L.take 5), List.length_take,
    Nat.min_eq_left hl, ← hr, sepConj_assoc]

/-- The done part after one more member. -/
theorem dn_facts {mw dn : List (BitVec 64)} {i : Nat} {w : BitVec 64} {vs : List MemberShape} {m' : MemberShape}
    (hml : 5 * (i + 1) ≤ mw.length) (hdnl : dn.length = 5 * i)
    (hdn1 : ∀ j, j < 5 * i → j % 5 ≠ 0 → dn.getD j 0#64 = mw.getD j 0#64)
    (hdn2 : ∀ m, m < i → lo32 dn (5 * m) = lo32 mw (5 * m) ∧
      (hi32 dn (5 * m)).toNat = (vs.getD m default).cvT.type)
    (hvl : vs.length = i)
    (hlo : w.setWidth 32 = (mw.getD (5 * i) 0#64).setWidth 32)
    (hhi : ((w >>> 32).setWidth 32).toNat = m'.cvT.type) :
    (dn ++ ((mw.drop (5 * i)).set 0 w).take 5).length = 5 * (i + 1) ∧
    (∀ j, j < 5 * (i + 1) → j % 5 ≠ 0 →
      (dn ++ ((mw.drop (5 * i)).set 0 w).take 5).getD j 0#64 = mw.getD j 0#64) ∧
    (∀ m, m < i + 1 → lo32 (dn ++ ((mw.drop (5 * i)).set 0 w).take 5) (5 * m) = lo32 mw (5 * m) ∧
      (hi32 (dn ++ ((mw.drop (5 * i)).set 0 w).take 5) (5 * m)).toNat = ((vs ++ [m']).getD m default).cvT.type) := by
  have hT : ∀ j, (((mw.drop (5 * i)).set 0 w).take 5).getD j 0#64 =
      if j < 5 then (if j = 0 then w else mw.getD (5 * i + j) 0#64) else 0#64 := by
    intro j
    simp only [List.getD_eq_getElem?_getD, List.getElem?_take, List.getElem?_set, List.length_drop,
      List.getElem?_drop]
    split
    · split
      · rename_i h1 h2; subst h2; simp only [ite_true]; rw [ite_eq_left (by lia)]; rfl
      · rename_i h1 h2; rw [ite_eq_right (Ne.symm h2)]
    · rfl
  have hA : ∀ j, (dn ++ ((mw.drop (5 * i)).set 0 w).take 5).getD j 0#64 =
      if j < 5 * i then dn.getD j 0#64 else (((mw.drop (5 * i)).set 0 w).take 5).getD (j - 5 * i) 0#64 := by
    intro j
    split
    · simp only [List.getD_eq_getElem?_getD]; rw [List.getElem?_append_left (by lia)]
    · simp only [List.getD_eq_getElem?_getD]; rw [List.getElem?_append_right (by lia), hdnl]
  refine ⟨?_, ?_, ?_⟩
  · simp only [List.length_append, List.length_take, List.length_set, List.length_drop, hdnl]; lia
  · intro j hj hj5
    rw [hA]
    split
    · rename_i h; exact hdn1 j h hj5
    · rename_i h
      rw [hT, ite_eq_left (by lia), ite_eq_right (by lia)]
      congr 1; lia
  · intro m hm
    by_cases hmi : m < i
    · have e1 : (vs ++ [m']).getD m default = vs.getD m default := by
        simp only [List.getD_eq_getElem?_getD]; rw [List.getElem?_append_left (by lia)]
      simp only [lo32, hi32] at hdn2 ⊢
      rw [hA, ite_eq_left (by lia), e1]
      exact hdn2 m hmi
    · have hmi' : m = i := by lia
      subst hmi'
      have e1 : (vs ++ [m']).getD m default = m' := by
        simp only [List.getD_eq_getElem?_getD]; rw [List.getElem?_append_right (by lia), hvl, Nat.sub_self]; rfl
      simp only [lo32, hi32]
      rw [hA, ite_eq_right (by lia), Nat.sub_self, hT, ite_eq_left (by lia), ite_eq_left rfl, e1]
      exact ⟨hlo, hhi⟩

/-! ## The frame -/

theorem frame_regions (ra : Int64) (t : MachineData) (r rt : BitVec 64) :
    Frame ra t r rt ⊢ memRegion (r + 56#64) 8 ∗ (memRegion r 8 ∗ memRegion (r + 8#64) 8 ∗ memRegion (r + 16#64) 8 ∗
      memRegion (r + 24#64) 8 ∗ memRegion (r + 32#64) 8 ∗ memRegion (r + 40#64) 8 ∗ memRegion (r + 48#64) 8) := by
  delta Frame
  refine SepProp.entails_trans (sepConj_mono (pointsTo64_memRegion _ _) (sepConj_mono (pointsTo64_memRegion _ _)
    (sepConj_mono (pointsTo64_memRegion _ _) (sepConj_mono (pointsTo64_memRegion _ _)
      (sepConj_mono (pointsTo64_memRegion _ _) (sepConj_mono_right (sepConj_mono_right
        (pointsTo64_memRegion _ _)))))))) ?_
  xent

/-- The stack area below the return cell, as the frame's seven cells and the area below them. -/
theorem frame7s {lo r : BitVec 64} (h : lo.toNat ≤ r.toNat) (hr : r.toNat + 56 < 2 ^ 64) :
    memRegion lo ((r + 56#64).toNat - lo.toNat) = memRegion r 8 ∗ memRegion (r + 8#64) 8 ∗
      memRegion (r + 16#64) 8 ∗ memRegion (r + 24#64) 8 ∗ memRegion (r + 32#64) 8 ∗ memRegion (r + 40#64) 8 ∗
      memRegion (r + 48#64) 8 ∗ memRegion lo (r.toNat - lo.toNat) := by
  have hn : (r + 56#64).toNat = r.toNat + 56 := by
    rw [BitVec.toNat_add]; simp only [BitVec.toNat_ofNat]; lia
  rw [frame7 (by lia)]
  have e0 : r + 56#64 - 56#64 = r := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have e1 : r + 56#64 - 48#64 = r + 8#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have e2 : r + 56#64 - 40#64 = r + 16#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have e3 : r + 56#64 - 32#64 = r + 24#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have e4 : r + 56#64 - 24#64 = r + 32#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have e5 : r + 56#64 - 16#64 = r + 40#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have e6 : r + 56#64 - 8#64 = r + 48#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  rw [e0, e1, e2, e3, e4, e5, e6]

/-! ## The room's used part -/

theorem pointsTo32_memRegion (a : BitVec 64) (v : BitVec 32) : (a ↦₃₂ v) ⊢ memRegion a 4 := by
  rw [pointsTo32_eq]; exact pointsToBytes_memRegion a _

/-- A W_IB list as bytes of the room. -/
theorem words32_memRegion : ∀ (a : BitVec 64) (vs : List (BitVec 32)), 4 * vs.length ≤ 2 ^ 64 →
    X86WP.Heap.pointsToWords32 a vs ⊢ memRegion a (4 * vs.length)
  | a, [], _ => by
    rw [X86WP.Heap.pointsToWords32_nil, List.length_nil, Nat.mul_zero, memRegion_zero]; exact SepProp.entails_refl _
  | a, v :: vs, h => by
    have hl : 4 * (v :: vs).length = 4 + 4 * vs.length := by simp only [List.length_cons]; lia
    rw [X86WP.Heap.pointsToWords32_cons, hl, memRegion_split a 4 _ (by lia)]
    exact sepConj_mono (pointsTo32_memRegion a v) (words32_memRegion (a + 4#64) vs (by lia))

/-- The room's used part after a member: the old part, `check_constant_val`'s bytes, the telescope's list and its
rounding, one span. -/
theorem tail_merge {base gr rt2 rt3 : BitVec 64} {bsl : List (BitVec 32)} {n : Nat} {Rest : SepProp}
    (h1 : base.toNat ≤ gr.toNat) (h2 : gr.toNat ≤ rt2.toNat) (hl : bsl.length = n)
    (h3 : rt3 = rt2 + BitVec.ofNat 64 (round8 (4 * n))) (h4 : rt2.toNat + round8 (4 * n) < 2 ^ 64) :
    memRegion base (gr.toNat - base.toNat) ∗ (memRegion gr (rt2.toNat - gr.toNat) ∗
      (X86WP.Heap.pointsToWords32 rt2 bsl ∗
        (memRegion (rt2 + BitVec.ofNat 64 (4 * n)) (round8 (4 * n) - 4 * n) ∗ Rest))) ⊢
    memRegion base (rt3.toNat - base.toNat) ∗ Rest := by
  have hr8 : 4 * n ≤ round8 (4 * n) := by unfold round8; lia
  have hrt3 : rt3.toNat = rt2.toNat + round8 (4 * n) := by
    rw [h3, BitVec.toNat_add, BitVec.toNat_ofNat]; lia
  rw [← sepConj_assoc, junk_join h1 h2]
  refine SepProp.entails_trans (sepConj_mono_right (sepConj_mono_left
    (words32_memRegion rt2 bsl (by lia)))) ?_
  rw [hl, ← sepConj_assoc (memRegion rt2 (4 * n)), ← memRegion_split rt2 (4 * n) _ (by lia),
    show 4 * n + (round8 (4 * n) - 4 * n) = rt3.toNat - rt2.toNat by lia, ← sepConj_assoc,
    junk_join (by lia) (by lia)]
  exact SepProp.entails_refl _

section Machine

variable [XHost] (T : TierI)

/-- The member loop's facts at a state with the same frame registers. -/
theorem MemRegs.of_eq {nd : Nat} {a : IArgs T RMA} {t : MachineData} {g : GM T} {u v : MachineData}
    (h : MemRegs T nd a t u g)
    (e1 : v.regs.rbx = u.regs.rbx) (e2 : v.regs.rsp = u.regs.rsp) (e3 : v.regs.rbp = u.regs.rbp)
    (e4 : v.regs.r12 = u.regs.r12) (e5 : v.regs.r13 = u.regs.r13) (e6 : v.regs.r14 = u.regs.r14)
    (e7 : v.regs.r15 = u.regs.r15) (e8 : v.df = false) (e9 : Kept u v) : MemRegs T nd a t v g := by
  obtain ⟨⟨htsp, hrbx, h14, h15, -, hkept, hS, hB, hs0, hal16, hMsW⟩, hrbp, hr13, hr12, rest⟩ := h
  refine ⟨⟨by rw [e2]; exact htsp, by rw [e1]; exact hrbx, by rw [e6]; exact h14, by rw [e7]; exact h15, e8, ?_,
    hS, hB, hs0, hal16, hMsW⟩, by rw [e3]; exact hrbp, by rw [e5]; exact hr13, by rw [e4]; exact hr12, rest⟩
  obtain ⟨k1, k2, k3, k4⟩ := hkept
  obtain ⟨j1, j2, j3, j4⟩ := e9
  exact ⟨j1.trans k1, j2.trans k2, j3.trans k3, j4.trans k4⟩

end Machine

end ConLecheX86.F2.Prove.F11.Drv.ReduceMembers
