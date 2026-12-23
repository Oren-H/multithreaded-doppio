import ConLecheX86.Prove.F1.PvAlls
import ConLecheX86.Prove.F1.PvFlat
import ConLecheX86.Prove.F1.PvCtors
import ConLecheX86.Prove.F1.PvRecs
import ConLecheX86.Prove.F1.ValLinkLemmas

open Kraken.X64

open ConLeche ConLeche.Frontend ConLecheX86.Model ConLecheX86.Model.Parse ConLecheX86.Prove.Store

namespace ConLecheX86.Prove.F1.ValLink

open ConLecheX86.Prove.F1

/-- validateIndH's `nPd`: the first type's numParams, `0` for no type. -/
def nPdOf (tys : List IndTypeRec) : Nat := (tys.map (·.numParams)).head?.getD 0

/-- The view of a line's records in INDBUF, at the resolved maps of `p` (pa_ind_res's result). -/
structure View (p : PState) (tys : List IndTypeRec) (cts : List IndCtorRec) (rcs : List IndRecRec)
    (ib : BitVec 64) (IW : List (BitVec 64)) (o oc or : Nat) (lb : BitVec 64) (LW : List (BitVec 64)) : Prop where
  tys : TysAt (namesR p) (exprsR p) lb LW IW o tys
  cts : CtsAt (namesR p) (exprsR p) lb LW IW oc cts
  rcs : RcsAt (namesR p) (exprsR p) lb LW IW or rcs
  iw64 : 8 * IW.length < 2 ^ 64
  lw64 : 8 * LW.length < 2 ^ 64

/-- The LISTBUF word offsets of the lists the steps walk: each type's `all` (`olsT`) and `ctors` (`olsC`) list,
each recursor's `all` list (`olsR`), as the pointer words of the blocks give them. -/
structure Offs (tys : List IndTypeRec) (rcs : List IndRecRec) (IW : List (BitVec 64)) (o or : Nat) (lb : BitVec 64)
    (LW : List (BitVec 64)) (olsT olsC olsR : List Nat) : Prop where
  lenT : olsT.length = tys.length
  lenC : olsC.length = tys.length
  lenR : olsR.length = rcs.length
  allT : ∀ i, i < tys.length → IW.getD (o + 20 * i + 1) 0#64 = lb + BitVec.ofNat 64 (8 * olsT.getD i 0) ∧
    olsT.getD i 0 + wn IW (o + 20 * i + 2) ≤ LW.length
  ctorsT : ∀ i, i < tys.length → IW.getD (o + 20 * i + 3) 0#64 = lb + BitVec.ofNat 64 (8 * olsC.getD i 0) ∧
    olsC.getD i 0 + wn IW (o + 20 * i + 4) ≤ LW.length
  allR : ∀ r, r < rcs.length → IW.getD (or + 15 * r + 1) 0#64 = lb + BitVec.ofNat 64 (8 * olsR.getD r 0) ∧
    olsR.getD r 0 + wn IW (or + 15 * r + 2) ≤ LW.length

/-- `pv_flat`'s ghost record at `pi_validate`'s call (the fields its `flatW`, `tix`, `ordOut` read). -/
def xFlat (lr : BitVec 64) (LR : List (BitVec 64)) (S ob : BitVec 64) (OW : List (BitVec 64)) (ib : BitVec 64)
    (IW : List (BitVec 64)) (o n c : Nat) (lb : BitVec 64) (LW : List (BitVec 64)) (olsC : List Nat) :
    PvFlat.Args :=
  ⟨lr, LR, S, ob, OW, ib, IW, o, n, c, lb, LW, olsC⟩

/-! ## Entries of the flattened lists and of ORD -/

/-- Entry `S cn i + j` of the flattened `ctors` lists is LISTBUF's word `ols[i] + j`. -/
theorem flatW_getD {LW : List (BitVec 64)} {ols : List Nat} {cn : Nat → Nat} {n i j : Nat}
    (hb : ∀ i, i < n → ols.getD i 0 + cn i ≤ LW.length) (hi : i < n) (hj : j < cn i) :
    ((List.range n).flatMap fun i => (LW.drop (ols.getD i 0)).take (cn i)).getD (S cn i + j) 0#64 =
      LW.getD (ols.getD i 0 + j) 0#64 := by
  rw [getD_flatMap_range _ cn _ (fun i hi => by
    have := hb i hi; simp only [List.length_take, List.length_drop]; omega) hi hj]
  simp [List.getD_eq_getElem?_getD, List.getElem?_drop, hj]

/-- Entry `S cn i + j` of `tix` is `i`. -/
theorem tix_getD {cn : Nat → Nat} {n i j : Nat} (hi : i < n) (hj : j < cn i) :
    ((List.range n).flatMap fun i => List.replicate (cn i) i).getD (S cn i + j) 0 = i := by
  rw [getD_flatMap_range _ cn _ (fun i _ => by simp) hi hj]
  simp [List.getD_eq_getElem?_getD, hj]

/-- ORD's word `2 k` after `pv_flat` is the `k`-th flattened name. -/
theorem ordOut_getD (x : PvFlat.Args) {k : Nat} (hk : k < x.c) :
    (PvFlat.ordOut x).getD (2 * k) 0#64 = (PvFlat.flatW x).getD k 0#64 := by
  unfold PvFlat.ordOut
  have hl : ((List.range x.c).flatMap fun k =>
      [(PvFlat.flatW x).getD k 0#64, BitVec.ofNat 64 ((PvFlat.tix x).getD k 0)]).length = 2 * x.c := by
    rw [length_flatMap_range _ (fun _ => 2) (fun _ _ => rfl), S_const]
  rw [List.getD_eq_getElem?_getD, List.getElem?_append_left (by omega), ← List.getD_eq_getElem?_getD]
  have := getD_flatMap_range (fun k => [(PvFlat.flatW x).getD k 0#64, BitVec.ofNat 64 ((PvFlat.tix x).getD k 0)])
    (fun _ => 2) 0#64 (n := x.c) (fun _ _ => rfl) hk (j := 0) (by omega)
  rw [S_const, Nat.add_zero] at this
  rw [this]; rfl

def Ent (LN : BitVec 64 → Option Nat) (FW : List (BitVec 64)) (TX : List Nat) (n : Nat) (IW : List (BitVec 64))
    (o : Nat) (cts : List IndCtorRec) (ord : Array (IndCtorRec × Handle)) : Prop :=
  ∀ k, k < ord.size → ∃ y, LN (FW.getD k 0#64) = some y ∧ ∃ (hy : y < cts.length), TX.getD k 0 < n ∧
    ord[k]? = some (cts[y], wn IW (o + 20 * TX.getD k 0 + 10))

/-- **The link, on clean hypotheses**: the steps' results with the ghost records' fields read off. -/
theorem validate_core {p : PState} {tys : List IndTypeRec} {cts : List IndCtorRec} {rcs : List IndRecRec}
    {ib : BitVec 64} {IW : List (BitVec 64)} {o oc or : Nat} {lb : BitVec 64} {LW : List (BitVec 64)}
    {olsT olsC olsR : List Nat} (FW : List (BitVec 64)) (TX : List Nat) (LN : BitVec 64 → Option Nat)
    (hv : View p tys cts rcs ib IW o oc or lb LW) (hof : Offs tys rcs IW o or lb LW olsT olsC olsR)
    (hU : tys.any (·.isUnsafe) = false) (hF : flagsBad tys = false)
    (hN : (tys.map (·.numParams)).all (· == nPdOf tys) = true)
    (hA1 : ∀ i, i < tys.length → wn IW (o + 20 * i + 2) = tys.length ∧
      ∀ j, j < tys.length → LW.getD (olsT.getD i 0 + j) 0#64 = IW.getD (o + 20 * j + 10) 0#64)
    (hA2 : ∀ r, r < rcs.length → wn IW (or + 15 * r + 2) = tys.length ∧
      ∀ j, j < tys.length → LW.getD (olsR.getD r 0 + j) 0#64 = IW.getD (o + 20 * j + 10) 0#64)
    (hFW : FW = (List.range tys.length).flatMap (fun i => (LW.drop (olsC.getD i 0)).take (wn IW (o + 20 * i + 4))))
    (hTX : TX = (List.range tys.length).flatMap (fun i => List.replicate (wn IW (o + 20 * i + 4)) i))
    (hLN : ∀ w, LN w =
      (List.range cts.length).foldl (fun acc y => if IW.getD (oc + 10 * y + 6) 0#64 = w then some y else acc) none)
    (hFl : FW.length = cts.length ∧ FW.Nodup)
    (hC : ∀ i, i < tys.length → ∀ j, j < wn IW (o + 20 * i + 4) →
      ∃ y, LN (FW.getD (S (fun i => wn IW (o + 20 * i + 4)) i + j) 0#64) = some y ∧
        ((wn IW (oc + 10 * y)).testBit 0 = true → wn IW (oc + 10 * y + 1) = j) ∧
        ((wn IW (oc + 10 * y)).testBit 1 = true →
          IW.getD (oc + 10 * y + 2) 0#64 = IW.getD (o + 20 * i + 10) 0#64) ∧
        ∃ len, piTeleLenH p.st (wn IW (oc + 10 * y + 9)) 0 = .ok len ∧ nPdOf tys + wn IW (oc + 10 * y + 7) = len)
    (hR : (∃ i, i < tys.length ∧ wn IW (o + 20 * i + 12) ≠ 0) ∨ ∀ r, r < rcs.length →
      wn IW (or + 15 * r + 11) = nPdOf tys ∧ wn IW (or + 15 * r + 10) = tys.length ∧
      wn IW (or + 15 * r + 9) = cts.length ∧
      ∀ T sx, p.st.viewN? (wn IW (or + 15 * r + 7)) = some (.str T sx) → p.st.decodeS sx = some "rec" →
        ∀ i, i < tys.length → wn IW (o + 20 * i + 10) = T →
          ∃ v, piSortTeleLenH p.st (wn IW (o + 20 * i + 14)) 0 = .ok v ∧
            ∀ len, v = some len → nPdOf tys + wn IW (or + 15 * r + 8) = len) :
    ∃ ordered, validateIndH p tys cts rcs = .ok (ordered, nPdOf tys) ∧ ordered.length = cts.length ∧
      ∀ k, k < cts.length → ∃ y, LN (FW.getD k 0#64) = some y ∧ ∃ (hy : y < cts.length),
        TX.getD k 0 < tys.length ∧ ordered[k]? = some (cts[y], wn IW (o + 20 * TX.getD k 0 + 10)) := by
  suffices hG : Gets (validateIndH p tys cts rcs) (fun r => r.2 = nPdOf tys ∧
      ∃ ord : Array (IndCtorRec × Handle), r.1 = ord.toList ∧ ord.size = cts.length ∧
        Ent LN FW TX tys.length IW o cts ord) by
    obtain ⟨⟨l, nn⟩, he, hn, ord, hl, hsz, hent⟩ := hG
    simp only at hn hl
    subst hn hl
    refine ⟨ord.toList, he, by simp [hsz], fun k hk => ?_⟩
    obtain ⟨y, h1, hy, h2, h3⟩ := hent k (by omega)
    exact ⟨y, h1, hy, h2, by rw [Array.getElem?_toList]; exact h3⟩
  obtain ⟨⟨hTlen, hT⟩, ⟨hClen, hCt⟩, ⟨hRlen, hRc⟩, hiw, hlw⟩ := hv
  have hnpd : (tys.map (·.numParams)).head?.getD 0 = nPdOf tys := rfl
  obtain ⟨tyN, hTN, htyN⟩ : ∃ l, tys.mapM (fun t => lk p.names t.cv.name) = .ok l ∧
      l = (List.range tys.length).map (fun i => wn IW (o + 20 * i + 10)) :=
    ⟨_, mapM_ok _ (fun i hi => lk_of (hT i hi).name), rfl⟩
  obtain ⟨tyT, hTT, htyT⟩ : ∃ l, tys.mapM (fun t => lk p.exprs t.cv.type) = .ok l ∧
      l = (List.range tys.length).map (fun i => wn IW (o + 20 * i + 14)) :=
    ⟨_, mapM_ok _ (fun i hi => lk_of (hT i hi).type), rfl⟩
  have hcn : ∀ i (hi : i < tys.length), tys[i].ctors.length = wn IW (o + 20 * i + 4) ∧
      tys[i].ctors.mapM (lk p.names) =
        .ok ((List.range (wn IW (o + 20 * i + 4))).map (fun j => wn LW (olsC.getD i 0 + j))) := by
    intro i hi
    obtain ⟨h1, h2⟩ := listAt_mapM (hT i hi).ctors (hof.ctorsT i hi).1 (hof.ctorsT i hi).2 hlw
    exact ⟨h1, by rw [h2, h1]; rfl⟩
  obtain ⟨lst, hLst, hlst⟩ : ∃ l, tys.mapM (fun t => t.ctors.mapM (lk p.names)) = .ok l ∧
      l = (List.range tys.length).map (fun i => (List.range (wn IW (o + 20 * i + 4))).map
        (fun j => wn LW (olsC.getD i 0 + j))) :=
    ⟨_, mapM_ok _ (fun i hi => (hcn i hi).2), rfl⟩
  obtain ⟨ctN, hCN, hctN⟩ : ∃ l, cts.mapM (fun c => lk p.names c.cv.name) = .ok l ∧
      l = (List.range cts.length).map (fun y => wn IW (oc + 10 * y + 6)) :=
    ⟨_, mapM_ok _ (fun y hy => lk_of (hCt y hy).name), rfl⟩
  have hbC : ∀ i, i < tys.length → olsC.getD i 0 + wn IW (o + 20 * i + 4) ≤ LW.length :=
    fun i hi => (hof.ctorsT i hi).2
  have hflat : lst.flatten = FW.map BitVec.toNat := by
    rw [hFW, hlst, List.map_flatMap, List.flatMap_def]
    congr 1
    apply List.map_congr_left
    intro i hi
    rw [map_toNat_take_drop LW _ _ (hbC i (List.mem_range.mp hi))]
  have hNd : lst.flatten.Nodup := by
    rw [hflat]
    exact List.pairwise_map.mpr (List.Pairwise.imp (fun {a b} (h : a ≠ b) (e : a.toNat = b.toNat) =>
      h (BitVec.toNat_inj.mp e)) hFl.2)
  have hFlen : lst.flatten.length = cts.length := by rw [hflat, List.length_map]; exact hFl.1
  have hS : S (fun i => wn IW (o + 20 * i + 4)) tys.length = cts.length := by
    have := hFl.1
    rw [hFW, length_flatMap_range _ (fun i => wn IW (o + 20 * i + 4)) (fun i hi => by
      have := hbC i hi; simp only [List.length_take, List.length_drop]; omega)] at this
    exact this
  unfold validateIndH
  simp only [hnpd, hU, hF, hN, Bool.false_eq_true, ↓reduceIte, hTN, hTT, hLst, hCN, ok_bind, hNd, hFlen,
    beq_self_eq_true]
  refine gets_bind_ok (forIn_unit_ok fun i hi => ?_) ?_
  · obtain ⟨h1, h2⟩ := listAt_mapM (hT i hi).all (hof.allT i hi).1 (hof.allT i hi).2 hlw
    have hall : tys[i].all.mapM (lk p.names) = .ok tyN := by
      rw [h2, htyN]
      have hl : tys[i].all.length = tys.length := h1.trans (hA1 i hi).1
      rw [hl]
      congr 1
      apply List.map_congr_left
      intro j hj
      have := (hA1 i hi).2 j (List.mem_range.mp hj)
      simp only [wn, this]
    simp only [hall, ok_bind, beq_self_eq_true, ↓reduceIte]
    rfl
  refine gets_bind_ok (forIn_unit_ok fun r hr => ?_) ?_
  · obtain ⟨h1, h2⟩ := listAt_mapM (hRc r hr).all (hof.allR r hr).1 (hof.allR r hr).2 hlw
    have hall : rcs[r].all.mapM (lk p.names) = .ok tyN := by
      rw [h2, htyN]
      have hl : rcs[r].all.length = tys.length := h1.trans (hA2 r hr).1
      rw [hl]
      congr 1
      apply List.map_congr_left
      intro j hj
      have := (hA2 r hr).2 j (List.mem_range.mp hj)
      simp only [wn, this]
    simp only [hall, ok_bind, beq_self_eq_true, ↓reduceIte]
    rfl
  refine gets_bind (gets_forIn (fun i ord => ord.size = S (fun i => wn IW (o + 20 * i + 4)) i ∧
      Ent LN FW TX tys.length IW o cts ord) ⟨rfl, fun k hk => absurd hk (Nat.not_lt_zero _)⟩
      fun i hi s hs => ?_) fun ord hord => ?_
  · have hi' : i < tys.length := by subst htyN hlst; simpa using hi
    have hzi : (tyN.zip lst)[i] = (wn IW (o + 20 * i + 10),
        (List.range (wn IW (o + 20 * i + 4))).map (fun j => wn LW (olsC.getD i 0 + j))) := by
      subst htyN hlst; simp
    simp only [hzi]
    refine gets_bind (gets_forIn (fun j s2 => s2.2 = j ∧ s2.1.size = S (fun i => wn IW (o + 20 * i + 4)) i + j ∧
        Ent LN FW TX tys.length IW o cts s2.1) ⟨rfl, hs.1, hs.2⟩ fun j hj s2 hs2 => ?_) fun s3 hs3 => ?_
    ·
      have hj' : j < wn IW (o + 20 * i + 4) := by simpa using hj
      obtain ⟨y, hy1, hcidx, hind, len, hlen, hnf⟩ := hC i hi' j hj'
      have hk : S (fun i => wn IW (o + 20 * i + 4)) i + j < cts.length := by
        have := S_lt (fun i => wn IW (o + 20 * i + 4)) hi'
        rw [hS] at this; omega
      have hfw : FW.getD (S (fun i => wn IW (o + 20 * i + 4)) i + j) 0#64 = LW.getD (olsC.getD i 0 + j) 0#64 := by
        rw [hFW]; exact flatW_getD hbC hi' hj'
      have htx : TX.getD (S (fun i => wn IW (o + 20 * i + 4)) i + j) 0 = i := by
        rw [hTX]; exact tix_getD hi' hj'
      have hy : y < cts.length := by
        have hy1' := hy1
        rw [hLN] at hy1'
        rcases foldl_last_mem _ _ _ _ _ hy1' with h | h
        · exact List.mem_range.mp h
        · cases h
      have hli : lastIdx ctN (wn LW (olsC.getD i 0 + j)) = some y := by
        rw [← hy1, hLN, hctN, show wn LW (olsC.getD i 0 + j) =
          (FW.getD (S (fun i => wn IW (o + 20 * i + 4)) i + j) 0#64).toNat by rw [hfw]]
        exact lastIdx_map_range (fun y => IW.getD (oc + 10 * y + 6) 0#64) _ cts.length
      have hct := hCt y hy
      have hcid : ∀ ci, cts[y].cidx = some ci → ci = j := fun ci h => by
        have h1 := hct.hasCidx
        rw [h] at h1
        have h2 : wn IW (oc + 10 * y + 1) = ci := by have := hct.cidx; rw [h] at this; exact this
        exact h2.symm.trans (hcidx (by simpa using h1))
      have hind' : ∀ iw, cts[y].induct = some iw → lk p.names iw = .ok (wn IW (o + 20 * i + 10)) := fun iw h => by
        have h1 := hct.hasInduct
        rw [h] at h1
        have h2 : p.names[iw]? = some (wn IW (oc + 10 * y + 2)) := by
          have := hct.induct; rw [h] at this; exact this
        rw [lk_of h2]
        have := hind (by simpa using h1)
        simp only [wn, this]
      have hty : lk p.exprs cts[y].cv.type = .ok (wn IW (oc + 10 * y + 9)) := lk_of hct.type
      have hnf' : nPdOf tys + cts[y].numFields = len := by rw [← hct.numFields]; exact hnf
      have hnew : s2.1.size = S (fun i => wn IW (o + 20 * i + 4)) i + j := hs2.2.1
      have hstep : Ent LN FW TX tys.length IW o cts (s2.1.push (cts[y], wn IW (o + 20 * i + 10))) := by
        intro k hk'
        rw [Array.size_push] at hk'
        rw [Array.getElem?_push]
        by_cases hke : k = s2.1.size
        · simp only [hke, ↓reduceIte]
          rw [hnew]
          refine ⟨y, hy1, hy, by rw [htx]; exact hi', by rw [htx]⟩
        · simp only [hke, ↓reduceIte]
          exact hs2.2.2 k (by omega)
      simp only [List.getElem_map, List.getElem_range, hli, List.getElem?_toArray, List.getElem?_eq_getElem hy]
      have hsz : (s2.1.push (cts[y], wn IW (o + 20 * i + 10))).size =
          S (fun i => wn IW (o + 20 * i + 4)) i + (j + 1) := by
        rw [Array.size_push, hnew]; omega
      rcases hcx : cts[y].cidx with _ | ci <;> rcases hix : cts[y].induct with _ | iw
      · simp only [hs2.1, hty, hlen, hnf', ok_bind, beq_self_eq_true, ↓reduceIte]
        exact ⟨_, rfl, _, rfl, rfl, hsz, hstep⟩
      · simp only [hs2.1, hind' iw hix, hty, hlen, hnf', ok_bind, beq_self_eq_true, ↓reduceIte]
        exact ⟨_, rfl, _, rfl, rfl, hsz, hstep⟩
      · simp only [hcid ci hcx, hs2.1, hty, hlen, hnf', ok_bind, beq_self_eq_true, ↓reduceIte]
        exact ⟨_, rfl, _, rfl, rfl, hsz, hstep⟩
      · simp only [hcid ci hcx, hs2.1, hind' iw hix, hty, hlen, hnf', ok_bind, beq_self_eq_true, ↓reduceIte]
        exact ⟨_, rfl, _, rfl, rfl, hsz, hstep⟩
    ·
      refine ⟨_, rfl, _, rfl, ?_, hs3.2.2⟩
      rw [hs3.2.1, S_succ]
      simp
  have hsz : ord.size = cts.length := by
    rw [hord.1, ← hS]; subst htyN hlst; simp
  have hfin : Gets (pure (ord.toList, nPdOf tys) : Except Exit (List (IndCtorRec × Handle) × Nat))
      (fun r => r.snd = nPdOf tys ∧ ∃ ord, r.fst = ord.toList ∧ ord.size = cts.length ∧
        Ent LN FW TX tys.length IW o cts ord) := ⟨_, rfl, rfl, ord, rfl, hsz, hord.2⟩
  by_cases hnest : (tys.any fun x => x.numNested != 0) = true
  · simp only [hnest, ↓reduceIte, List.forIn_nil]
    exact hfin
  have hRok := hR.resolve_left fun ⟨i, hi, hne⟩ => hnest (List.any_eq_true.mpr
    ⟨tys[i], List.getElem_mem hi, by rw [← (hT i hi).numNested]; simpa using hne⟩)
  have hrc : ∀ ri (hri : ri < rcs.length),
      recCheck p (nPdOf tys) tys.length ord.toList.length tyN tyT rcs[ri] = .ok () := by
    intro ri hri
    obtain ⟨hP, hM, hMi, hstr⟩ := hRok ri hri
    have hrt := hRc ri hri
    have e1 : rcs[ri].numParams = nPdOf tys := hrt.numParams.symm.trans hP
    have e2 : rcs[ri].numMotives = tys.length := hrt.numMotives.symm.trans hM
    have e3 : rcs[ri].numMinors = ord.toList.length := by
      rw [← hrt.numMinors, hMi, ← hsz]; exact Array.length_toList.symm
    unfold recCheck
    rw [lk_of hrt.name, ok_bind]
    simp only [e1, e2, e3, beq_self_eq_true, ↓reduceIte]
    split
    next T x hvn =>
      by_cases hd : p.st.decodeS x = some "rec"
      · simp only [hd, beq_self_eq_true, ↓reduceIte]
        refine bind_ok_eq (forIn_unit_ok fun i hi => ?_) rfl
        have hi' : i < tys.length := by subst htyN htyT; simpa using hi
        have hzi : (tyN.zip tyT)[i] = (wn IW (o + 20 * i + 10), wn IW (o + 20 * i + 14)) := by
          subst htyN htyT; simp
        simp only [hzi]
        by_cases hT' : wn IW (o + 20 * i + 10) = T
        · obtain ⟨v, hv, hvl⟩ := hstr T x hvn hd i hi' hT'
          simp only [hT', beq_self_eq_true, ↓reduceIte, hv, ok_bind]
          cases v with
          | none => rfl
          | some l =>
            have e : nPdOf tys + rcs[ri].numIndices = l := by rw [← hrt.numIndices]; exact hvl l rfl
            simp only [e, beq_self_eq_true, ↓reduceIte]
            rfl
        · simp only [beq_iff_eq, hT', ↓reduceIte]
          rfl
      · simp only [beq_iff_eq, hd, ↓reduceIte]
        rfl
    next => rfl
  simp only [hnest, Bool.false_eq_true, ↓reduceIte]
  exact gets_bind_ok (forIn_unit_ok fun ri hri => by simp only [hrc ri hri, ok_bind]; rfl) hfin

/-- **The link.** Every step's result on a return, and the view, give `validateIndH = .ok`. `xf`: pv_flat's
ghost record; `xc`: pv_ctors's, ORD = pv_flat's output; `xr`: pv_recs's. -/
theorem validate_link {p : PState} {tys : List IndTypeRec} {cts : List IndCtorRec} {rcs : List IndRecRec}
    {lr : BitVec 64} {LR : List (BitVec 64)} {S ob : BitVec 64} {OW : List (BitVec 64)}
    {ib : BitVec 64} {IW : List (BitVec 64)} {o oc or : Nat} {lb : BitVec 64} {LW : List (BitVec 64)}
    {B : BitVec 64} {AW : List (BitVec 64)} {olsT olsC olsR : List Nat}
    (hv : View p tys cts rcs ib IW o oc or lb LW) (hof : Offs tys rcs IW o or lb LW olsT olsC olsR)
    (hU : tys.any (·.isUnsafe) = false) (hF : flagsBad tys = false)
    (hN : (tys.map (·.numParams)).all (· == nPdOf tys) = true)
    (hA1 : PvAlls.AllsOK ⟨lr, LR, ib, IW, o, tys.length, 20, lb, LW, olsT, o, tys.length⟩)
    (hA2 : PvAlls.AllsOK ⟨lr, LR, ib, IW, or, rcs.length, 15, lb, LW, olsR, o, tys.length⟩)
    (hFl : (PvFlat.flatW (xFlat lr LR S ob OW ib IW o tys.length cts.length lb LW olsC)).length = cts.length ∧
      (PvFlat.flatW (xFlat lr LR S ob OW ib IW o tys.length cts.length lb LW olsC)).Nodup)
    (hC : ∀ i, i < tys.length → ∀ j,
      j < PvCtors.cnt ⟨lr, LR, S, ob, PvFlat.ordOut (xFlat lr LR S ob OW ib IW o tys.length cts.length lb LW olsC),
        ib, IW, o, tys.length, oc, cts.length, B, AW, p.st, nPdOf tys⟩ i →
      PvCtors.CtorOK ⟨lr, LR, S, ob, PvFlat.ordOut (xFlat lr LR S ob OW ib IW o tys.length cts.length lb LW olsC),
        ib, IW, o, tys.length, oc, cts.length, B, AW, p.st, nPdOf tys⟩ i j)
    (hR : PvRecs.Nested ⟨lr, LR, ib, IW, o, tys.length, cts.length, or, rcs.length, B, AW, p.st, nPdOf tys⟩ ∨
      ∀ r, r < rcs.length →
        PvRecs.RecOK ⟨lr, LR, ib, IW, o, tys.length, cts.length, or, rcs.length, B, AW, p.st, nPdOf tys⟩ r) :
    ∃ ordered, validateIndH p tys cts rcs = .ok (ordered, nPdOf tys) ∧ ordered.length = cts.length ∧
      ∀ k, k < cts.length →
        ∃ y, PvCtors.lastName ⟨lr, LR, S, ob,
            PvFlat.ordOut (xFlat lr LR S ob OW ib IW o tys.length cts.length lb LW olsC),
            ib, IW, o, tys.length, oc, cts.length, B, AW, p.st, nPdOf tys⟩
          ((PvFlat.flatW (xFlat lr LR S ob OW ib IW o tys.length cts.length lb LW olsC)).getD k 0#64) = some y ∧
        ∃ (hy : y < cts.length),
          (PvFlat.tix (xFlat lr LR S ob OW ib IW o tys.length cts.length lb LW olsC)).getD k 0 < tys.length ∧
          ordered[k]? = some (cts[y], wn IW (o + 20 *
            (PvFlat.tix (xFlat lr LR S ob OW ib IW o tys.length cts.length lb LW olsC)).getD k 0 + 10)) := by
  have hS : ValLink.S (fun i => wn IW (o + 20 * i + 4)) tys.length = cts.length := by
    have := hFl.1
    rw [show PvFlat.flatW (xFlat lr LR S ob OW ib IW o tys.length cts.length lb LW olsC) =
        (List.range tys.length).flatMap (fun i => (LW.drop (olsC.getD i 0)).take (wn IW (o + 20 * i + 4)))
        from rfl, length_flatMap_range _ (fun i => wn IW (o + 20 * i + 4)) (fun i hi => by
      have := (hof.ctorsT i hi).2; simp only [List.length_take, List.length_drop]; omega)] at this
    exact this
  refine validate_core (PvFlat.flatW (xFlat lr LR S ob OW ib IW o tys.length cts.length lb LW olsC))
    (PvFlat.tix (xFlat lr LR S ob OW ib IW o tys.length cts.length lb LW olsC))
    (PvCtors.lastName ⟨lr, LR, S, ob, PvFlat.ordOut (xFlat lr LR S ob OW ib IW o tys.length cts.length lb LW olsC),
      ib, IW, o, tys.length, oc, cts.length, B, AW, p.st, nPdOf tys⟩)
    hv hof hU hF hN hA1 hA2 rfl rfl (fun _ => rfl) hFl (fun i hi j hj => ?_) hR
  obtain ⟨y, h1, h2, h3, len, h4, h5⟩ := hC i hi j hj
  have hk : ValLink.S (fun i => wn IW (o + 20 * i + 4)) i + j < cts.length := by
    have := S_lt (fun i => wn IW (o + 20 * i + 4)) hi
    rw [hS] at this; omega
  refine ⟨y, ?_, h2, h3, len, h4, h5⟩
  rw [← ordOut_getD (xFlat lr LR S ob OW ib IW o tys.length cts.length lb LW olsC) hk]
  exact h1

end ConLecheX86.Prove.F1.ValLink
