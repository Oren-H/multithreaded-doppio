-- Holds text of con-leche (https://github.com/leanprover/con-leche; Apache License 2.0: LICENSES/con-leche-LICENSE), changed.
import ConLecheX86.F2.Prove.F10.PrepCutsC16
import ConLecheX86.F2.Prove.F10.PrepC
import ConLecheX86.F2.Prove.F10.PrepCC16
import ConLecheX86.F2.Store.Views2
import ConLecheX86.F2.Gen.OpenIf

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open ConLecheX86.Model ConLecheX86.Model.Prep ConLecheX86.Prove.Store ConLecheX86.Prove.F1.Decl
open ConLecheX86.F2.Prove.F10.Prep ConLecheX86.F2.Prove.F10.PrepPure
open ConLecheX86.Prove.F10.Prep (OrderImg OrderCells OrderAcc ofOrder)
open ConLecheX86.Prove.F1 (GiveUpAt)

namespace ConLecheX86.F2.Prove.F10.PrepareC16
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F10 ConLecheX86.Prove.F10.PrepareC16

variable [XHost]

/-! ## Pure facts of the front pass -/

omit [XHost] in
theorem mapM_ok_length {α β ε : Type} (f : α → Except ε β) :
    ∀ (l : List α) (ks : List β), l.mapM f = .ok ks → ks.length = l.length
  | [], ks, h => by
    simp only [List.mapM_nil, Pure.pure, Except.pure, Except.ok.injEq] at h
    subst h; rfl
  | a :: l, ks, h => by
    rw [List.mapM_cons] at h
    cases hf : f a with
    | error e => simp [hf, bind, Except.bind] at h
    | ok b =>
      cases hl : l.mapM f with
      | error e => simp [hf, hl, bind, Except.bind] at h
      | ok bs =>
        simp only [hf, hl, bind, Except.bind, Pure.pure, Except.pure, Except.ok.injEq] at h
        subst h
        simp [mapM_ok_length f l bs hl]

omit [XHost] in
theorem keys_len {H : HoistSpec} (x : Args H) (hkeys : keysH x.pre.toList = .ok x.keys)
    (hpre5 : x.pre.size = 5) : x.keys.length = 5 := by
  have := mapM_ok_length _ _ _ hkeys
  rw [this, Array.length_toList, hpre5]

omit [XHost] in
theorem picks_len {H : HoistSpec} (x : Args H) : (picks x).length = x.keys.length := by
  simp [picks, picksH]

omit [XHost] in
theorem mOf_le {H : HoistSpec} (x : Args H) (hds : DeclsOK (x.pre ++ x.ds) x.d) (hpre5 : x.pre.size = 5) :
    mOf x ≤ x.d.n := by
  have h1 := restIdx_length_le (sel x) x.ds.size
  have h2 := hds.size
  simp only [Array.size_append, hpre5] at h2
  unfold mOf; lia

omit [XHost] in
theorem cellsF_length {H : HoistSpec} (x : Args H) (cs : List (BitVec 32)) (k : Nat) (hk : k ≤ 5)
    (hkl : x.keys.length = 5) (hm : mOf x ≤ cs.length) : (cellsF x cs k).length = cs.length := by
  have hF : (frontIdx (picks x) 0).length = 5 := by rw [frontIdx_length, picks_len, hkl]
  unfold cellsF restC
  simp only [List.length_append, List.length_map, List.length_take, List.length_drop, hF]
  unfold mOf at hm ⊢
  lia

/-- The value of slot `k` of the front. -/
def fval (o : Option Nat) (j : Nat) : Nat := match o with | some i => 5 + i | none => j

omit [XHost] in
theorem frontIdx_getD : ∀ (ps : List (Option Nat)) (j k : Nat), k < ps.length →
    (frontIdx ps j).getD k 0 = fval (ps[k]?.getD none) (j + k)
  | [], _, _, h => absurd h (Nat.not_lt_zero _)
  | o :: ps, j, 0, _ => by cases o <;> simp [frontIdx, fval]
  | o :: ps, j, k + 1, h => by
    simp only [frontIdx, List.getD_cons_succ, List.getElem?_cons_succ]
    rw [frontIdx_getD ps (j + 1) k (by simp at h; lia)]
    congr 1; lia

omit [XHost] in
theorem take_five_drop (cs : List (BitVec 32)) (k : Nat) (hk : k < 5) (hc : 5 ≤ cs.length) :
    (cs.take 5).drop k = cs.getD k 0#32 :: (cs.take 5).drop (k + 1) := by
  rw [List.drop_eq_getElem_cons (by simp; lia)]
  congr 1
  rw [List.getElem_take, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by lia), Option.getD_some]

omit [XHost] in
theorem cellsF_getD {H : HoistSpec} (x : Args H) (cs : List (BitVec 32)) (k : Nat) (hk : k < 5)
    (hkl : x.keys.length = 5) (hc : 5 ≤ cs.length) : (cellsF x cs k).getD k 0#32 = cs.getD k 0#32 := by
  have hF : (frontIdx (picks x) 0).length = 5 := by rw [frontIdx_length, picks_len, hkl]
  unfold cellsF
  rw [take_five_drop cs k hk hc]
  have hl : (((frontIdx (picks x) 0).take k).map (BitVec.ofNat 32)).length = k := by simp; lia
  simp only [List.append_assoc, List.cons_append]
  rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (by lia), hl, Nat.sub_self]
  rfl

omit [XHost] in
theorem cellsF_set {H : HoistSpec} (x : Args H) (cs : List (BitVec 32)) (k : Nat) (hk : k < 5)
    (hkl : x.keys.length = 5) (hc : 5 ≤ cs.length) :
    (cellsF x cs k).set k (BitVec.ofNat 32 ((frontIdx (picks x) 0).getD k 0)) = cellsF x cs (k + 1) := by
  have hF : (frontIdx (picks x) 0).length = 5 := by rw [frontIdx_length, picks_len, hkl]
  unfold cellsF
  rw [take_five_drop cs k hk hc]
  have hl : (((frontIdx (picks x) 0).take k).map (BitVec.ofNat 32)).length = k := by simp; lia
  have ht : (frontIdx (picks x) 0).take (k + 1) =
      (frontIdx (picks x) 0).take k ++ [(frontIdx (picks x) 0).getD k 0] := by
    rw [List.take_add_one, List.getElem?_eq_getElem (by lia), List.getD_eq_getElem?_getD,
      List.getElem?_eq_getElem (by lia)]
    rfl
  rw [ht]
  simp only [List.append_assoc, List.cons_append, List.map_append, List.map_cons, List.map_nil,
    List.nil_append]
  rw [List.set_append_right _ _ (by lia), hl, Nat.sub_self]
  rfl

omit [XHost] in
theorem front_val_nz {H : HoistSpec} (x : Args H) (cs : List (BitVec 32)) (hpick : PickOK x cs) (kk : Nat)
    (hk : kk < 5) (hkl : x.keys.length = 5) (hnz : cs.getD kk 0#32 ≠ 0#32) :
    cs.getD kk 0#32 - 1#32 = BitVec.ofNat 32 ((frontIdx (picks x) 0).getD kk 0) := by
  rw [frontIdx_getD (picks x) 0 kk (by rw [picks_len, hkl]; exact hk)]
  have hp := hpick kk hk
  have hlt := (cs.getD kk 0#32).isLt
  have hnz' : (cs.getD kk 0#32).toNat ≠ 0 := fun h => hnz (BitVec.eq_of_toNat_eq (by simpa using h))
  cases ho : (picks x)[kk]?.getD none with
  | none => rw [ho] at hp; simp [enc] at hp; exact absurd hp hnz'
  | some i =>
    rw [ho] at hp
    simp only [enc] at hp
    apply BitVec.eq_of_toNat_eq
    simp only [fval, BitVec.toNat_sub, BitVec.toNat_ofNat]
    lia

omit [XHost] in
theorem front_val_z {H : HoistSpec} (x : Args H) (cs : List (BitVec 32)) (hpick : PickOK x cs) (kk : Nat)
    (hk : kk < 5) (hkl : x.keys.length = 5) (hz : cs.getD kk 0#32 = 0#32) :
    kk = (frontIdx (picks x) 0).getD kk 0 := by
  rw [frontIdx_getD (picks x) 0 kk (by rw [picks_len, hkl]; exact hk)]
  have hp := hpick kk hk
  rw [hz] at hp
  cases ho : (picks x)[kk]?.getD none with
  | none => simp [fval]
  | some i => rw [ho] at hp; simp [enc] at hp; lia

/-- The order the front pass leaves in ORDER[0, M): the front, then the rest. -/
def ordL {H : HoistSpec} (x : Args H) : List Nat := frontIdx (picks x) 0 ++ restIdx (sel x) x.ds.size

omit [XHost] in
theorem picks_lt {H : HoistSpec} (x : Args H) : ∀ i ∈ (picks x).filterMap id, i < x.ds.toList.length := by
  intro i hi
  rw [List.mem_filterMap] at hi
  obtain ⟨o, ho, hoi⟩ := hi
  simp only [id] at hoi
  subst hoi
  simp only [picks, picksH, List.mem_map] at ho
  obtain ⟨k, -, hk⟩ := ho
  exact (List.findIdx?_eq_some_iff_getElem.mp hk).1

omit [XHost] in
theorem frontIdx_lt (n : Nat) : ∀ (ps : List (Option Nat)) (k : Nat), (∀ i ∈ ps.filterMap id, i < n) →
    k + ps.length ≤ 5 → ∀ j ∈ frontIdx ps k, j < 5 + n
  | [], _, _, _, j, hj => by simp [frontIdx] at hj
  | o :: ps, k, hps, hl, j, hj => by
    simp only [frontIdx, List.mem_cons] at hj
    simp only [List.length_cons] at hl
    rcases hj with rfl | hj
    · cases o with
      | none => show k < 5 + n; lia
      | some i =>
        have := hps i (List.mem_filterMap.mpr ⟨some i, by simp, rfl⟩)
        show 5 + i < 5 + n; lia
    · refine frontIdx_lt n ps (k + 1) (fun i hi => hps i ?_) (by lia) j hj
      rw [List.mem_filterMap] at hi ⊢
      obtain ⟨a, ha, h⟩ := hi
      exact ⟨a, List.mem_cons_of_mem _ ha, h⟩

omit [XHost] in
theorem restIdx_lt (S : List Nat) (n : Nat) : ∀ j ∈ restIdx S n, j < 5 + n := by
  intro j hj
  simp only [restIdx, List.mem_map, List.mem_filter, List.mem_range] at hj
  obtain ⟨a, ⟨ha, -⟩, rfl⟩ := hj
  lia

omit [XHost] in
theorem ordL_length {H : HoistSpec} (x : Args H) (hkl : x.keys.length = 5) : (ordL x).length = mOf x := by
  simp only [ordL, mOf, List.length_append, frontIdx_length, picks_len, hkl]

omit [XHost] in
theorem ordL_lt {H : HoistSpec} (x : Args H) (hkl : x.keys.length = 5) : ∀ j ∈ ordL x, j < 5 + x.ds.size := by
  intro j hj
  rcases List.mem_append.mp hj with hj | hj
  · have := frontIdx_lt x.ds.toList.length (picks x) 0 (picks_lt x) (by rw [picks_len, hkl]; lia) j hj
    simpa using this
  · exact restIdx_lt _ _ j hj

omit [XHost] in
theorem map_toNat_ofNat : ∀ (L : List Nat), (∀ j ∈ L, j < 2 ^ 32) → (L.map (BitVec.ofNat 32)).map BitVec.toNat = L
  | [], _ => rfl
  | j :: L, h => by
    simp only [List.map_cons, BitVec.toNat_ofNat, List.cons.injEq]
    exact ⟨Nat.mod_eq_of_lt (h j (by simp)), map_toNat_ofNat L (fun i hi => h i (by simp [hi]))⟩

omit [XHost] in
theorem filterMap_get (all : Array DeclH) : ∀ (L : List Nat), (∀ j ∈ L, j < all.size) →
    L.filterMap (all[·]?) = L.map (fun j => all.toList[j]!)
  | [], _ => rfl
  | j :: L, h => by
    have hj := h j (by simp)
    have ih := filterMap_get all L (fun i hi => h i (by simp [hi]))
    simp [hj, ih, List.getElem!_eq_getElem?_getD]

omit [XHost] in
theorem cellsF_five {H : HoistSpec} (x : Args H) (cs : List (BitVec 32)) (hkl : x.keys.length = 5) :
    cellsF x cs 5 = (ordL x).map (BitVec.ofNat 32) ++ cs.drop (mOf x) := by
  have hF : (frontIdx (picks x) 0).length = 5 := by rw [frontIdx_length, picks_len, hkl]
  unfold cellsF restC ordL
  rw [List.take_of_length_le (show (frontIdx (picks x) 0).length ≤ 5 by lia),
    List.drop_eq_nil_of_le (show (cs.take 5).length ≤ 5 by simp; lia), List.append_nil, List.map_append]

omit [XHost] in
theorem cellsF_take {H : HoistSpec} (x : Args H) (cs : List (BitVec 32)) (hkl : x.keys.length = 5) :
    (cellsF x cs 5).take (mOf x) = (ordL x).map (BitVec.ofNat 32) := by
  rw [cellsF_five x cs hkl]
  exact List.take_left' (by rw [List.length_map, ordL_length x hkl])

omit [XHost] in
theorem cellsF_drop {H : HoistSpec} (x : Args H) (cs : List (BitVec 32)) (hkl : x.keys.length = 5)
    (hdrop : cs.drop 5 = x.o.cells.drop 5) : (cellsF x cs 5).drop (mOf x) = x.o.cells.drop (mOf x) := by
  rw [cellsF_five x cs hkl, List.drop_left' (by rw [List.length_map, ordL_length x hkl])]
  have h6 : mOf x = 5 + (mOf x - 5) := by unfold mOf; lia
  rw [h6, ← List.drop_drop, hdrop, List.drop_drop]

omit [XHost] in
theorem ordL_ofOrder {H : HoistSpec} (x : Args H) (hkl : x.keys.length = 5) (hpre5 : x.pre.size = 5) :
    ofOrder (x.pre ++ x.ds) (ordL x) =
      (frontList x.ds.toList x.pre.toList (picks x) ++ dropIdx (sel x) x.ds.toList 0).toArray := by
  unfold ofOrder
  rw [filterMap_get _ _ (fun j hj => by have := ordL_lt x hkl j hj; simp [hpre5]; lia)]
  rw [Array.toList_append]
  have e : x.ds.size = x.ds.toList.length := by simp
  unfold ordL
  rw [e, List.map_append,
    frontIdx_map x.pre.toList x.ds.toList (picks x) 0 (by simp [hpre5]) (by rw [picks_len, hkl]; lia) (picks_lt x),
    restIdx_map x.pre.toList x.ds.toList (sel x) (by simp [hpre5]), List.drop_zero]

omit [XHost] in
theorem prepH_eq {H : HoistSpec} (x : Args H) (hkeys : keysH x.pre.toList = .ok x.keys)
    (hcol : collides (picks x) = false) :
    prepH x.st x.pre x.ds =
      .ok (hoistH x.st (frontList x.ds.toList x.pre.toList (picks x) ++ dropIdx (sel x) x.ds.toList 0).toArray) := by
  simp only [picks] at hcol
  simp only [prepH, hkeys, bind, Except.bind, hcol]
  rfl

omit [XHost] in
/-- The model's result from the hoist's: `prepH` returns the records of the hoisted order. -/
theorem prep_post {H : HoistSpec} (x : Args H) (cs : List (BitVec 32)) (ord : List Nat)
    (hkl : x.keys.length = 5) (hpre5 : x.pre.size = 5) (hkeys : keysH x.pre.toList = .ok x.keys)
    (hcol : collides (picks x) = false) (hsz : 5 + x.ds.size ≤ 2 ^ 28)
    (h : ofOrder (x.pre ++ x.ds) ord =
      hoistH x.st (ofOrder (x.pre ++ x.ds) (((cellsF x cs 5).take (mOf x)).map (·.toNat)))) :
    prepH x.st x.pre x.ds = .ok (ofOrder (x.pre ++ x.ds) ord) := by
  rw [h, cellsF_take x cs hkl, map_toNat_ofNat _ (fun j hj => by have := ordL_lt x hkl j hj; lia),
    ordL_ofOrder x hkl hpre5, prepH_eq x hkeys hcol]

omit [XHost] in
theorem cellsF_bnd {H : HoistSpec} (x : Args H) (cs : List (BitVec 32)) (hkl : x.keys.length = 5)
    (hpre5 : x.pre.size = 5) : ∀ j < mOf x, ((cellsF x cs 5).getD j 0#32).toNat < (x.pre ++ x.ds).size := by
  intro j hj
  have hl := ordL_length x hkl
  rw [cellsF_five x cs hkl, List.getD_eq_getElem?_getD, List.getElem?_append_left (by simp; lia),
    List.getElem?_map, List.getElem?_eq_getElem (by lia)]
  have := ordL_lt x hkl _ (List.getElem_mem (show j < (ordL x).length by lia))
  simp only [Option.map_some, Option.getD_some, BitVec.toNat_ofNat, Array.size_append, hpre5]
  lia

omit [XHost] in
theorem split8 (r : BitVec 64) (d : Nat) (hd : d + 8 < 2 ^ 64) :
    memRegion (r - BitVec.ofNat 64 (d + 8)) (d + 8) =
      memRegion (r - 8#64) 8 ∗ memRegion (r - 8#64 - BitVec.ofNat 64 d) d := by
  rw [memRegion_split_top (n := 8) (by lia) hd, show d + 8 - 8 = d by lia]
  have ha : r - BitVec.ofNat 64 (d + 8) = r - 8#64 - BitVec.ofNat 64 d := by
    rw [BitVec.ofNat_add]; generalize BitVec.ofNat 64 d = D; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  rw [ha]

omit [XHost] in
/-- The grant of `dh + 48` bytes below the entry `rsp` (`q + 40`): the four pushed words, the pad, the call's
return slot, the callee's grant. -/
theorem grant48 (q : BitVec 64) (dh : Nat) (hd : dh + 48 < 2 ^ 64) :
    memRegion (q + 40#64 - BitVec.ofNat 64 (dh + 48)) (dh + 48) =
      memRegion (q + 32#64) 8 ∗ (memRegion (q + 24#64) 8 ∗ (memRegion (q + 16#64) 8 ∗ (memRegion (q + 8#64) 8 ∗
        (memRegion q 8 ∗ (memRegion (q - 8#64) 8 ∗ memRegion (q - 8#64 - BitVec.ofNat 64 dh) dh))))) := by
  rw [show dh + 48 = (dh + 40) + 8 by lia, split8 (q + 40#64) (dh + 40) (by lia),
    show q + 40#64 - 8#64 = q + 32#64 by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia),
    show dh + 40 = (dh + 32) + 8 by lia, split8 (q + 32#64) (dh + 32) (by lia),
    show q + 32#64 - 8#64 = q + 24#64 by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia),
    show dh + 32 = (dh + 24) + 8 by lia, split8 (q + 24#64) (dh + 24) (by lia),
    show q + 24#64 - 8#64 = q + 16#64 by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia),
    show dh + 24 = (dh + 16) + 8 by lia, split8 (q + 16#64) (dh + 16) (by lia),
    show q + 16#64 - 8#64 = q + 8#64 by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia),
    show dh + 16 = (dh + 8) + 8 by lia, split8 (q + 8#64) (dh + 8) (by lia),
    show q + 8#64 - 8#64 = q by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia), split8 q dh (by lia)]

omit [XHost] in
/-- The memory after a call whose post opens two ghost values under a pure fact. -/
theorem sat_open2 {α β : Type} {A B F : SepProp} {φ : α → β → Prop} {C : α → β → SepProp}
    {m : Mem 64} (hm : m ⊨ A ∗ B ∗ ((∃∗ a, ∃∗ b, ⌜φ a b⌝ ∗ C a b) ∗ F)) :
    ∃ a b, φ a b ∧ m ⊨ A ∗ B ∗ (C a b ∗ F) := by
  obtain ⟨h, hh, hk⟩ := hm
  simp only [sepExists_sepConj, sepConj_sepExists] at hh
  obtain ⟨a, b, hh⟩ := hh
  simp only [] at hh
  rw [sepConj_assoc (⌜φ a b⌝), sepConj_pure_left_comm, sepConj_pure_left_comm, pure_sepConj] at hh
  exact ⟨a, b, hh.1, h, hh.2, hk⟩

/-- `sat_open2` under a WP judgement. -/
theorem wpS_open2 {α β : Type} {p : Program} {Q : MachineData → Prop} {E : Int64 → MachineData → Prop}
    {s : MachineData} {A B F : SepProp} {φ : α → β → Prop} {C : α → β → SepProp}
    (h : ∀ a b, φ a b → wpS p Q E s (Satisfies (A ∗ B ∗ (C a b ∗ F)))) :
    wpS p Q E s (Satisfies (A ∗ B ∗ ((∃∗ a, ∃∗ b, ⌜φ a b⌝ ∗ C a b) ∗ F))) :=
  fun m hm => let ⟨a, b, hφ, hm'⟩ := sat_open2 hm; h a b hφ m hm'

end ConLecheX86.F2.Prove.F10.PrepareC16
