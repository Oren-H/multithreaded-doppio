import ConLecheX86.F2.Prove.F11.Blk.CtorGroupsC
import ConLecheX86.M4b.Proof.Facts.ExprOps
import ConLecheX86.M1.LinkBase
import ConLecheX86.M1.LinkInternAux
import ConLecheX86.F2.Prove.F11.G0.Contracts
import ConLecheX86.F2.Prove.F11.View
import ConLecheX86.F2.Prove.Lvl.Zeroness
import ConLecheX86.F2.Model2.Copy1
import ConLecheX86.F2.Store.Store2
import ConLecheX86.F2.Store.Views2
import ConLecheX86.F2.Store.Facts2
import ConLecheX86.F2.Gen.OpenIf
import ConLecheX86.Prove.F11.Blk.CGModel

open Kraken.X64

open ConLecheX86.Model ConLecheX86.Model.Ind ConLecheX86.Prove.Store
open ConLecheX86.Prove.F11 (lo32 hi32)
open_if_ns ConLecheX86.Prove.F11.G0
open_if_ns ConLecheX86.F2.Prove.F11.G0

namespace ConLecheX86.F2.Prove.F11.Blk
open_if_ns ConLecheX86.Prove.F11.Blk
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F11 ConLecheX86.Prove.F11.Blk

variable {σ : Type} [IndCtx σ]

theorem cgm_units_e_ge (v : NodeE) : 3 ≤ (Node.e v).units := by
  have := ConLecheX86.Prove.F11.Blk.cgm_words_e_ge v
  unfold Node.units; split <;> omega

theorem cgm_lt_cap2 {st : Store} (hwf : st.WF2) {h : Handle} {v : NodeE} (hv : st.viewE? h = some v) :
    2 ≤ h ∧ h + (Node.e v).units ≤ st.cap := by
  obtain ⟨ent, he, hn⟩ := ConLecheX86.Prove.F11.Blk.cgm_entry_of_viewE hv
  obtain ⟨h1, h2⟩ := hwf.span h ent he
  rw [hn] at h2
  exact ⟨h1, Nat.le_trans h2 hwf.top_le⟩

theorem cgNode_span {st : Store} {us : List (BitVec 32)} (hwf : st.WF2) (har : ArenaOK2 st us) {h : Handle}
    {v : NodeE} (hv : st.viewE? h = some v) : 1 ≤ h ∧ h + 3 ≤ us.length ∧ h + 3 ≤ st.cap := by
  obtain ⟨h1, h2⟩ := cgm_lt_cap2 hwf hv
  have h3 := cgm_units_e_ge v
  rw [har.len]
  refine ⟨by cgomega, ?_, ?_⟩
  · exact Nat.le_trans (Nat.add_le_add_left h3 h) h2
  · exact Nat.le_trans (Nat.add_le_add_left h3 h) h2

theorem cgNode_tag {st : Store} {us : List (BitVec 32)} (har : ArenaOK2 st us) {h : Handle} {v : NodeE}
    (hv : st.viewE? h = some v) : (us.getD h 0).toNat % 256 = tagOf (.e v) := by
  obtain ⟨ent, he, hn⟩ := ConLecheX86.Prove.F11.Blk.cgm_entry_of_viewE hv
  have := (har.node h ent he).1.tag
  rw [hn] at this
  simpa [fld, hdrAt, BitVec.toNat_setWidth] using this

theorem cgm_fields {st : Store} {us : List (BitVec 32)} (har : ArenaOK2 st us) {h : Handle} {v : NodeE}
    (hv : st.viewE? h = some v) : FieldsOK2 us h (.e v) := by
  obtain ⟨ent, he, hn⟩ := ConLecheX86.Prove.F11.Blk.cgm_entry_of_viewE hv
  have := (har.node h ent he).2
  rwa [hn] at this

theorem cgNode_app {st : Store} {us : List (BitVec 32)} (hwf : st.WF2) (har : ArenaOK2 st us) {h f a : Handle}
    (hv : st.viewE? h = some (.app f a)) :
    (us.getD (h + 1) 0#32).toNat = f ∧ (st.viewE? f).isSome ∧ f + 3 ≤ h := by
  have hF : us.getD (h + 1) 0 = BitVec.ofNat 32 f := (cgm_fields har hv).1
  have hf32 : (f : Nat) < 2 ^ 32 :=
    ConLecheX86.Prove.F11.Blk.cgm_kid_lt hwf.toWF hv (c := f) (by simp [Node.kids])
  obtain ⟨h1, -, h3, -⟩ := ConLecheX86.Prove.F11.Blk.cgm_echild2 hwf.toWF hv (Or.inl rfl)
  refine ⟨?_, h1, h3⟩
  exact unit_nat hF hf32

theorem cgNode_const {st : Store} {us : List (BitVec 32)} (hwf : st.WF2) (har : ArenaOK2 st us) {h n ls : Handle}
    (hv : st.viewE? h = some (.const n ls)) :
    (us.getD (h + 2) 0#32).toNat = n ∧ (us.getD (h + 3) 0#32).toNat = ls ∧ h + 4 ≤ us.length := by
  have hF : u64At us (h + 2) = pack n ls := cgm_fields har hv
  have hn32 : (n : Nat) < 2 ^ 32 :=
    ConLecheX86.Prove.F11.Blk.cgm_kid_lt hwf.toWF hv (c := n) (by simp [Node.kids])
  have hu32 : (ls : Nat) < 2 ^ 32 :=
    ConLecheX86.Prove.F11.Blk.cgm_kid_lt hwf.toWF hv (c := ls) (by simp [Node.kids])
  obtain ⟨h0, h1⟩ := u64At_pack hF hn32 hu32
  obtain ⟨-, hsp⟩ := cgm_lt_cap2 hwf hv
  have hw : (Node.e (.const n ls)).units = 2 * (Node.e (.const n ls)).words := units_big rfl
  have hw3 := ConLecheX86.Prove.F11.Blk.cgm_words_e_ge (.const n ls)
  refine ⟨unit_nat h0 hn32, unit_nat h1 hu32, ?_⟩
  rw [har.len]; cgomega

open ConLecheX86.Link.Ind.Facts

/-! ## The block's constructors against the BLOCK words -/

open ConLecheX86.Prove.F1.Decl

/-- The block, read: `k` TYPEs, `nC` CTORs, the RECs; the constructors as `blockSplit` lists them. -/
theorem cgm_block {x : CGArgs σ} (hok : CGOK x) :
    x.block.length ≥ x.k + x.nC ∧
    x.ctors = (((x.block.drop x.k).take x.nC).map ConLecheX86.Prove.F11.Blk.cgm_ctorOf).map (fun c => (c.1, c.2.2)) ∧
    (∀ i (hi : i < x.block.length), ciKind x.block[i] = if i < x.k then 1 else if i < x.k + x.nC then 2 else 3) ∧
    x.o + 1 + membersWords x.block ≤ x.btop ∧ MembersAt x.bw x.btop (x.o + 1) x.block := by
  obtain ⟨nT, nC', nR, hT, hC, hR, hlen, hhdr, hkind, htop, hmem⟩ := hok.blk
  have hnT := hok.nT
  have e0 : x.bw.getD x.o 0 = x.bw.getD x.o 0#64 := rfl
  have hk : nT = x.k := by
    rw [e0, hhdr] at hnT; omega
  have hc : nC' = x.nC := by
    show nC' = (x.bw.getD x.o 0).toNat / 2 ^ 16 % 2 ^ 16
    rw [e0, hhdr]; omega
  subst hk hc
  obtain ⟨ts, rs, hsp⟩ := ConLecheX86.Prove.F11.Blk.cgm_split x.block x.k x.nC hkind
  refine ⟨by omega, ?_, hkind, htop, hmem⟩
  show cgCtors x.block = _
  simp only [cgCtors, hsp]

theorem cg_ctors_len {x : CGArgs σ} (hok : CGOK x) : x.ctors.length = x.nC := by
  obtain ⟨hl, hc, -⟩ := cgm_block hok
  rw [hc, List.length_map, List.length_map, List.length_take, List.length_drop]; omega

theorem cg_header_lt {x : CGArgs σ} (hok : CGOK x) : x.o < x.bw.length := by
  obtain ⟨-, -, -, ht, -⟩ := cgm_block hok
  have := hok.blk_top
  omega

/-- The record words of constructor `j` (word `recW j`): its type (w2 low), its field count (w3 high), in BLOCK. -/
theorem cg_ctor_words {x : CGArgs σ} (hok : CGOK x) {j : Nat} (hj : j < x.nC) :
    (x.ctors.getD j default).1.type = (lo32 x.bw (x.recW j + 2)).toNat ∧
      (x.ctors.getD j default).2 = (hi32 x.bw (x.recW j + 3)).toNat ∧ x.recW j + 4 ≤ x.bw.length := by
  obtain ⟨hl, hc, hkind, htop, hmem⟩ := cgm_block hok
  have hi : x.k + j < x.block.length := by omega
  have hg : x.ctors.getD j default =
      ((ConLecheX86.Prove.F11.Blk.cgm_ctorOf x.block[x.k + j]).1, (ConLecheX86.Prove.F11.Blk.cgm_ctorOf x.block[x.k + j]).2.2) := by
    rw [hc, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_map, List.getElem?_take, if_pos hj,
      List.getElem?_drop, List.getElem?_eq_getElem hi]
    rfl
  have hkd : ciKind x.block[x.k + j] = 2 := by
    rw [hkind (x.k + j) hi]; split <;> (try split) <;> omega
  have hw : ∀ i' (h' : i' < x.k + j), ciWords (x.block[i']'(by omega)) = 4 := by
    intro i' h'
    apply ConLecheX86.Prove.F11.Blk.cgm_ciWords
    rw [hkind i' (by omega)]
    split <;> (try split) <;> omega
  have hma := ConLecheX86.Prove.F11.Blk.cgm_memberAt x.block (x.o + 1) (x.k + j) hi hmem hw
  have hwl := ConLecheX86.Prove.F11.Blk.cgm_membersWords_ge x.block
  have hbt := hok.blk_top
  revert hg hkd hma
  generalize x.block[x.k + j] = c
  intro hg hkd hma
  cases c with
  | ctorInfo cvF2 nP nF T =>
    simp only [MemberAt, CVAt] at hma
    obtain ⟨-, ⟨-, -, hty⟩, -, h3, hnP⟩ := hma
    rw [hg]
    simp only [ConLecheX86.Prove.F11.Blk.cgm_ctorOf]
    have e2 : x.o + 1 + 4 * (x.k + j) = x.recW j := by simp only [ConLecheX86.F2.Prove.F11.Blk.CGArgs.recW]; omega
    rw [e2] at hty h3
    have h3lt := (x.bw.getD (x.recW j + 3) 0#64).isLt
    refine ⟨?_, ?_, ?_⟩
    · rw [← hty]; simp [lo32, BitVec.toNat_setWidth]
    · simp only [hi32, BitVec.toNat_setWidth, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, h3]
      omega
    · simp only [ConLecheX86.F2.Prove.F11.Blk.CGArgs.recW]; omega
  | _ => simp [ciKind] at hkd

theorem cg_type_node {x : CGArgs σ} (hok : CGOK x) {j : Nat} (hj : j < x.nC) :
    ((IndCtx.store x.s).viewE? (x.ctors.getD j default).1.type).isSome := by
  have hl := cg_ctors_len hok
  apply hok.types
  have hj' : j < x.ctors.length := by omega
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj', Option.getD_some]
  exact List.getElem_mem hj'

/-- A member code is at most `k`. -/
theorem cg_code_le {x : CGArgs σ} (hok : CGOK x) (j : Nat) : x.code j ≤ x.k := by
  simp only [ConLecheX86.F2.Prove.F11.Blk.CGArgs.code, cgCode]
  split
  · omega
  · generalize hm : cgMemberP (IndCtx.store x.s) x.names x.lvls x.nP (x.ctors.getD j default) = o
    cases o with
    | none => simp
    | some i =>
      simp only [Option.getD_some]
      simp only [cgMemberP] at hm
      split at hm
      · simp at hm
      · simp only [cgMemberIdxP] at hm
        split at hm
        · split at hm
          · obtain ⟨hlt, -⟩ := List.findIdx?_eq_some_iff_getElem.mp hm
            have := hok.nms_len
            simp only [ConLecheX86.F2.Prove.F11.Blk.CGArgs.names, List.length_map] at hlt
            omega
          · simp at hm
        · simp at hm

/-! ## The model's answer -/

theorem cg_blockGroups {x : CGArgs σ} (hok : CGOK x) :
    blockGroups x.names x.lvls x.nP x.k x.ctors x.s = .ok (cgGroups x, x.s) := by
  have hwf := hok.arena.1
  unfold blockGroups
  by_cases hk1 : x.k = 1
  · have hb : (x.k == 1) = true := by rw [hk1]; rfl
    rw [if_pos hb]
    have hg : cgGroups x = [x.ctors] := by
      simp only [cgGroups, cgCode, hk1, if_true]
      simp
    rw [hg]; rfl
  · have hb : (x.k == 1) = false := by rw [beq_eq_false_iff_ne]; exact hk1
    rw [hb, if_neg (by simp)]
    apply ConLecheX86.Prove.F11.Blk.cgm_mapM_run
    intro m hm
    have hmk : m < x.k := List.mem_range.mp hm
    apply ConLecheX86.Prove.F11.Blk.cgm_filterM_run
    intro c hc
    rw [ConLecheX86.Prove.F11.Blk.cgm_bind_run (ConLecheX86.Prove.F11.Blk.cgm_ctorMember_run hwf.toWF (hok.types c hc))]
    simp only [cgCode, if_neg hk1]
    cases cgMemberP (IndCtx.store x.s) x.names x.lvls x.nP c with
    | none =>
      have : (x.k == m) = false := by rw [beq_eq_false_iff_ne]; omega
      simp only [Option.getD_none, this]; rfl
    | some t => rfl

/-! ## Counting the groups -/

/-- The entries of group `m` among the first `j` constructors. -/
def cgCnt (x : CGArgs σ) (m j : Nat) : Nat := ((List.range j).filter fun i => x.code i == m).length

/-- The CS words written before group `m`'s constructor `j` is looked at. -/
def cgCsDone (x : CGArgs σ) (m j : Nat) : List (BitVec 64) :=
  ((List.range m).flatMap fun m' => (x.idx m').flatMap fun i => cgEntry x i m') ++
    (((List.range j).filter fun i => x.code i == m).flatMap fun i => cgEntry x i m)

/-- The MS words after groups `0 .. m-1`. -/
def cgMsDone (x : CGArgs σ) (m : Nat) : List (BitVec 64) :=
  x.ms.mapIdx fun i w => if i % 5 = 2 ∧ i / 5 < m then
    BitVec.ofNat 64 (x.ctor0 (i / 5) + 2 ^ 32 * x.cnt (i / 5)) else w

theorem cgCnt_zero (x : CGArgs σ) (m : Nat) : cgCnt x m 0 = 0 := by
  simp [cgCnt]

theorem cgCnt_succ (x : CGArgs σ) (m j : Nat) :
    cgCnt x m (j + 1) = cgCnt x m j + (if x.code j = m then 1 else 0) := by
  unfold cgCnt
  rw [List.range_succ, List.filter_append, List.length_append]
  by_cases h : x.code j = m <;> simp [h]

theorem cgCnt_nC (x : CGArgs σ) (m : Nat) : cgCnt x m x.nC = x.cnt m := rfl

theorem cg_ctor0_zero (x : CGArgs σ) : x.ctor0 0 = 0 := by
  simp [ConLecheX86.F2.Prove.F11.Blk.CGArgs.ctor0]

theorem cg_ctor0_succ (x : CGArgs σ) (m : Nat) : x.ctor0 (m + 1) = x.ctor0 m + x.cnt m := by
  unfold ConLecheX86.F2.Prove.F11.Blk.CGArgs.ctor0
  rw [List.range_succ, List.map_append, List.sum_append]
  simp

/-- The entries of the groups below `m` among the first `n` constructors. -/
def cgm_S (x : CGArgs σ) (n m : Nat) : Nat := ((List.range m).map fun m' => cgCnt x m' n).sum

theorem cgm_S_succ_m (x : CGArgs σ) (n m : Nat) : cgm_S x n (m + 1) = cgm_S x n m + cgCnt x m n := by
  unfold cgm_S
  rw [List.range_succ, List.map_append, List.sum_append]
  simp

theorem cgm_S_succ (x : CGArgs σ) (n : Nat) : ∀ m, cgm_S x (n + 1) m = cgm_S x n m + (if x.code n < m then 1 else 0)
  | 0 => by simp [cgm_S]
  | m + 1 => by
    rw [cgm_S_succ_m, cgm_S_succ_m, cgm_S_succ x n m, cgCnt_succ]
    split <;> split <;> split <;> omega

theorem cgm_S_zero (x : CGArgs σ) : ∀ m, cgm_S x 0 m = 0
  | 0 => by simp [cgm_S]
  | m + 1 => by rw [cgm_S_succ_m, cgm_S_zero x m, cgCnt_zero]

theorem cgm_S_le (x : CGArgs σ) (m : Nat) : ∀ n, cgm_S x n m ≤ n
  | 0 => by rw [cgm_S_zero]; exact Nat.le_refl 0
  | n + 1 => by
    rw [cgm_S_succ]
    have := cgm_S_le x m n
    split <;> omega

theorem cgm_cnt_mono (x : CGArgs σ) (m j : Nat) : ∀ d, cgCnt x m j ≤ cgCnt x m (j + d)
  | 0 => Nat.le_refl _
  | d + 1 => by
    rw [← Nat.add_assoc, cgCnt_succ]
    have := cgm_cnt_mono x m j d
    omega

theorem cg_ctor0_le (x : CGArgs σ) (m : Nat) {j : Nat} (hj : j ≤ x.nC) : x.ctor0 m + cgCnt x m j ≤ x.nC := by
  have e : x.ctor0 m = cgm_S x x.nC m := rfl
  have h1 := cgm_cnt_mono x m j (x.nC - j)
  rw [Nat.add_sub_cancel' hj] at h1
  have h2 := cgm_S_le x (m + 1) x.nC
  rw [cgm_S_succ_m] at h2
  omega

omit [IndCtx σ] in
theorem cgm_flat3 (x : CGArgs σ) (m : Nat) : ∀ l : List Nat,
    (l.flatMap fun i => cgEntry x i m).length = 3 * l.length
  | [] => by simp
  | i :: l => by
    rw [List.flatMap_cons, List.length_append, cgm_flat3 x m l]
    simp [cgEntry]; omega

theorem cgm_groups_length (x : CGArgs σ) : ∀ m,
    ((List.range m).flatMap fun m' => (x.idx m').flatMap fun i => cgEntry x i m').length = 3 * x.ctor0 m
  | 0 => by simp [ConLecheX86.F2.Prove.F11.Blk.CGArgs.ctor0]
  | m + 1 => by
    rw [List.range_succ, List.flatMap_append, List.length_append, cgm_groups_length x m, cg_ctor0_succ]
    simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil]
    rw [cgm_flat3]
    simp only [ConLecheX86.F2.Prove.F11.Blk.CGArgs.cnt]
    omega

theorem cgCsDone_length (x : CGArgs σ) (m j : Nat) :
    (cgCsDone x m j).length = 3 * (x.ctor0 m + cgCnt x m j) := by
  unfold cgCsDone
  rw [List.length_append, cgm_groups_length, cgm_flat3]
  simp only [cgCnt]
  omega

theorem cgCsDone_succ (x : CGArgs σ) (m j : Nat) :
    cgCsDone x m (j + 1) = cgCsDone x m j ++ (if x.code j = m then cgEntry x j m else []) := by
  unfold cgCsDone
  rw [List.range_succ, List.filter_append, List.flatMap_append, List.append_assoc]
  by_cases h : x.code j = m <;> simp [h]

theorem cgCsDone_zero_zero (x : CGArgs σ) : cgCsDone x 0 0 = [] := by
  simp [cgCsDone]

theorem cgCsDone_next (x : CGArgs σ) (m : Nat) : cgCsDone x (m + 1) 0 = cgCsDone x m x.nC := by
  unfold cgCsDone
  rw [List.range_succ, List.flatMap_append]
  simp [ConLecheX86.F2.Prove.F11.Blk.CGArgs.idx]

theorem cgCsDone_k (x : CGArgs σ) : cgCsDone x x.k 0 = cgCsWords x := by
  simp [cgCsDone, cgCsWords]

theorem cgMsDone_zero (x : CGArgs σ) : cgMsDone x 0 = x.ms := by
  apply List.ext_getElem
  · simp [cgMsDone]
  · intro i h1 h2
    simp [cgMsDone, List.getElem_mapIdx]

theorem cgMsDone_length (x : CGArgs σ) (m : Nat) : (cgMsDone x m).length = x.ms.length := by
  simp [cgMsDone]

theorem cgMsDone_getD (x : CGArgs σ) (m : Nat) : (cgMsDone x m).getD (5 * m + 2) 0 = x.ms.getD (5 * m + 2) 0 := by
  have hc : ¬ ((5 * m + 2) % 5 = 2 ∧ (5 * m + 2) / 5 < m) := by omega
  simp only [cgMsDone, List.getD_eq_getElem?_getD, List.getElem?_mapIdx]
  cases x.ms[5 * m + 2]? with
  | none => rfl
  | some w => simp only [Option.map_some, Option.getD_some, if_neg hc]

theorem cgMsDone_succ (x : CGArgs σ) (m : Nat) :
    cgMsDone x (m + 1) = (cgMsDone x m).set (5 * m + 2) (BitVec.ofNat 64 (x.ctor0 m + 2 ^ 32 * x.cnt m)) := by
  apply List.ext_getElem
  · simp [cgMsDone]
  · intro i h1 h2
    rw [List.getElem_set]
    simp only [cgMsDone, List.getElem_mapIdx]
    by_cases hi : 5 * m + 2 = i
    · subst hi
      have e : (5 * m + 2) / 5 = m := by omega
      have hc : (5 * m + 2) % 5 = 2 ∧ (5 * m + 2) / 5 < m + 1 := by omega
      rw [if_pos hc, if_pos rfl, e]
    · rw [if_neg hi]
      by_cases hc : i % 5 = 2 ∧ i / 5 < m
      · have hc' : i % 5 = 2 ∧ i / 5 < m + 1 := by omega
        rw [if_pos hc, if_pos hc']
      · have hc' : ¬ (i % 5 = 2 ∧ i / 5 < m + 1) := by omega
        rw [if_neg hc, if_neg hc']

theorem cgMsDone_k {x : CGArgs σ} (hok : CGOK x) : cgMsDone x x.k = cgMs x := by
  apply List.ext_getElem
  · simp [cgMsDone, cgMs]
  · intro i h1 h2
    simp only [cgMsDone, cgMs, List.getElem_mapIdx]
    have hl := hok.ms_len
    have hi : i < x.ms.length := by simpa [cgMsDone] using h1
    by_cases hc : i % 5 = 2
    · have hc' : i % 5 = 2 ∧ i / 5 < x.k := ⟨hc, by omega⟩
      rw [if_pos hc', if_pos hc]
    · have hc' : ¬ (i % 5 = 2 ∧ i / 5 < x.k) := fun h => hc h.1
      rw [if_neg hc', if_neg hc]

end ConLecheX86.F2.Prove.F11.Blk
