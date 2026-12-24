import ConLecheX86.F2.Prove.F1.Gap.Obj.ObjIdC

open Kraken.X64

open Kraken.X64.Parser
open X86WP (XHost XInfixAt)
open ConLeche ConLeche.Frontend

namespace ConLecheX86.Prove.F1.PlacedObj

open ConLecheX86.Prove.F1 ConLecheX86.Prove.F1.Obj ConLecheX86.Prove.F1.Desc ConLecheX86.Prove.F1.PiObj
open ConLecheX86.F2.Prove.F1.Gap (Rd Spans Pairs)
open ConLeche.Json (parseValue parseMembers parseAfterMember parseStringRest skipWs)

attribute [local irreducible] ConLecheX86.F2.Prove.F1.Gap.Rd.cells

/-! ## The members read, by places -/

def ContO (q : Rd) (k : Nat) (L : List (BitVec 8)) (kws : List (String × Json)) (c : Nat) : Prop := ∃ kvs, PiObj.ContO L kvs c ∧ KR q k kvs kws

/-- After a member's value. -/
def ContA (q : Rd) (k : Nat) (L : List (BitVec 8)) (kws : List (String × Json)) (c : Nat) : Prop := ∃ kvs, PiObj.ContA L kvs c ∧ KR q k kvs kws

/-- The object read: the text's value, and the members by places. -/
def ValO (q : Rd) (k : Nat) (L : List (BitVec 8)) (kws : List (String × Json)) (c : Nat) : Prop :=
  ∃ kvs, parseValue (line L) = some (.obj kvs, line (L.drop c)) ∧ KR q k kvs kws

theorem contO_open {q : Rd} {k : Nat} {L : List (BitVec 8)} {c : Nat} (h0 : line L = 0x7B :: line (L.drop 1)) (hws : skipWs (line (L.drop 1)) = line (L.drop c))
    (hno : ∀ r, line (L.drop c) ≠ 0x7D :: r) : ContO q k L [] c := ⟨[], PiObj.contO_open h0 hws hno, .nil⟩

theorem valueO_empty {q : Rd} {k : Nat} {L : List (BitVec 8)} {c : Nat} (h0 : line L = 0x7B :: line (L.drop 1)) (hws : skipWs (line (L.drop 1)) = line (L.drop c))
    (hcl : line (L.drop c) = 0x7D :: line (L.drop (c + 1))) : ValO q k L [] (c + 1) := ⟨[], PiObj.valueO_empty h0 hws hcl, .nil⟩

theorem contA_member {q : Rd} {k j : Nat} {L : List (BitVec 8)} {kws : List (String × Json)} {c c1 c2 c3 : Nat} {l₁ : List UInt8} {key : String}
    (hj : j < (tabOf k).m) (hkey : Key.ofString key = keyOf k j) (hO : ContO q k L kws c) (hq : line (L.drop c) = 0x22 :: l₁)
    (hs : parseStringRest l₁ = some (key, line (L.drop c1))) (hws1 : skipWs (line (L.drop c1)) = line (L.drop c2))
    (hcol : line (L.drop c2) = 0x3A :: line (L.drop (c2 + 1))) (hws2 : skipWs (line (L.drop (c2 + 1))) = line (L.drop c3)) :
    ∀ v w c4, parseValue (line (L.drop c3)) = some (v, line (L.drop c4)) → VR q k j v w → c3 ≤ c4 → ContA q k L (kws ++ [(key, w)]) c4 := by
  obtain ⟨kvs, h1, h2⟩ := hO
  exact fun v w c4 hv hr hc => ⟨_, PiObj.contA_member h1 hq hs hws1 hcol hws2 v c4 hv hc, h2.snoc hj hkey hr⟩

theorem contA_comma {q : Rd} {k : Nat} {L : List (BitVec 8)} {kws : List (String × Json)} {c4 c5 c6 : Nat} (hA : ContA q k L kws c4)
    (hws1 : skipWs (line (L.drop c4)) = line (L.drop c5)) (hcomma : line (L.drop c5) = 0x2C :: line (L.drop (c5 + 1)))
    (hws2 : skipWs (line (L.drop (c5 + 1))) = line (L.drop c6)) : ContO q k L kws c6 := by
  obtain ⟨kvs, h1, h2⟩ := hA
  exact ⟨kvs, PiObj.contA_comma h1 hws1 hcomma hws2, h2⟩

theorem contA_close {q : Rd} {k : Nat} {L : List (BitVec 8)} {kws : List (String × Json)} {c4 c5 : Nat} (hA : ContA q k L kws c4)
    (hws1 : skipWs (line (L.drop c4)) = line (L.drop c5)) (hcl : line (L.drop c5) = 0x7D :: line (L.drop (c5 + 1))) : ValO q k L kws (c5 + 1) := by
  obtain ⟨kvs, h1, h2⟩ := hA
  exact ⟨kvs, PiObj.contA_close h1 hws1 hcl, h2⟩

/-! ## The values of the rows -/

section Rows
variable {q : Rd} {k j : Nat}

theorem vr_plain {v : Json} (h4 : (rowOf k j).vk ≠ 4) (h3 : (rowOf k j).vk ≠ 3) (h0 : idk k j = 0) : VR q k j v v := by
  unfold VR; rw [ite_eq_right h4, ite_eq_right h3, ite_eq_left h0]

theorem vr_id {u p : Nat} (h1 : (rowOf k j).vk = 1) (h0 : idk k j ≠ 0) (h : q.stands (idk k j) u p) : VR q k j (.num (u : Int)) (.num (p : Int)) := by
  unfold VR; rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right h0]; exact ⟨u, p, rfl, rfl, h⟩

theorem vr_ids {us ps : List Nat} (h3 : (rowOf k j).vk = 3) (h : Pairs (q.stands (idk k j)) us ps) :
    VR q k j (.arr (us.map NatList.numJ)) (.arr (ps.map NatList.numJ)) := by
  unfold VR; rw [ite_eq_right (by omega), ite_eq_left h3]; exact ⟨us, ps, rfl, rfl, h⟩

theorem vr_list {vs ws : List Json} (h4 : (rowOf k j).vk = 4) (h : Pairs (ObjV q (rowOf k j).sub) vs ws) : VR q k j (.arr vs) (.arr ws) := by
  unfold VR; rw [ite_eq_left h4]; exact ⟨vs, ws, rfl, rfl, h⟩

end Rows

/-! ## The loop's facts -/

/-- At `pi_obj__member`: the cursor `c` at a key's opening quote (after `{` or `,` and whitespace). -/
structure MInv (q : Rd) (x : OArgs) (c : Nat) (kvs : List (String × Json)) (sn : Nat) (cc : Cells) : Prop where
  c_le : c ≤ x.L.length
  nolf : 0x0A#8 ∉ x.L.take c
  cont : ContO q x.k x.L kvs c
  st : OSt x kvs sn cc

structure VInv (q : Rd) (x : OArgs) (c3 j : Nat) (key : String) (kvs : List (String × Json)) (sn : Nat) (cc : Cells) :
    Prop where
  c_le : c3 ≤ x.L.length
  nolf : 0x0A#8 ∉ x.L.take c3
  cont : ∀ v w c4, parseValue (line (x.L.drop c3)) = some (v, line (x.L.drop c4)) → VR q x.k j v w → c3 ≤ c4 →
    ContA q x.k x.L (kvs ++ [(key, w)]) c4
  j_lt : j < (tabOf x.k).m
  key : Key.ofString key = keyOf x.k j
  free : sn.testBit j = false
  st : OSt x kvs sn cc

/-- At `pi_obj__after`: the cursor `c4` after a member's value. -/
structure AInv (q : Rd) (x : OArgs) (c4 : Nat) (kvs : List (String × Json)) (sn : Nat) (cc : Cells) : Prop where
  c_le : c4 ≤ x.L.length
  nolf : 0x0A#8 ∉ x.L.take c4
  cont : ContA q x.k x.L kvs c4
  st : OSt x kvs sn cc

/-- At `pi_obj__close`: the cursor `c` at the closing `}`, the object of the members `kvs` read up to it. -/
structure CInv (q : Rd) (x : OArgs) (c : Nat) (kvs : List (String × Json)) (sn : Nat) (cc : Cells) : Prop where
  c_lt : c < x.L.length
  nolf : 0x0A#8 ∉ x.L.take (c + 1)
  val : ValO q x.k x.L kvs (c + 1)
  st : OSt x kvs sn cc

/-- The kind's area after `Tr`: the top not lower, the base and the capacity kept. -/
private theorem tr_area {k o : Nat} {c c' : Cells} (h : Tr k o c c') :
    (areaOf k c).n ≤ (areaOf k c').n ∧ (areaOf k c').b = (areaOf k c).b ∧
      (areaOf k c').W.length = (areaOf k c).W.length := by
  obtain ⟨_, _, hI, hR, _⟩ := h
  unfold areaOf
  by_cases h4 : k = 4
  · simp only [h4, ↓reduceIte] at hR ⊢; exact ⟨hR.2.2.1, hR.1, hR.2.1⟩
  · simp only [h4, ↓reduceIte] at hI ⊢; exact ⟨hI.2.2.1, hI.1, hI.2.1⟩

private theorem area_ok {k : Nat} {c : Cells} (h : c.OK) :
    (areaOf k c).n ≤ (areaOf k c).W.length ∧ (areaOf k c).b.toNat + 8 * (areaOf k c).W.length < 2 ^ 64 := by
  unfold areaOf; split
  · exact h.2.2
  · exact h.2.1

private theorem bw_pos {k : Nat} (h1 : 1 ≤ k) (h5 : k ≤ 5) : 1 ≤ blockWords k := by
  rcases (show k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 by omega) with rfl | rfl | rfl | rfl | rfl <;> decide

private theorem put_lo {LW : List (BitVec 64)} {top j : Nat} {xs : List Nat} (htop : top ≤ LW.length)
    (hj : j < top) (d : BitVec 64) : (NatList.put LW top xs).getD j d = LW.getD j d := by
  simp only [NatList.put, List.getD_eq_getElem?_getD, List.append_assoc]
  rw [List.getElem?_append_left (by simp; omega), List.getElem?_take]
  simp [hj]

private theorem put_mid {LW : List (BitVec 64)} {top j : Nat} {xs : List Nat} (htop : top ≤ LW.length)
    (hj : j < xs.length) : (NatList.put LW top xs).getD (top + j) 0#64 = BitVec.ofNat 64 xs[j] := by
  simp only [NatList.put, List.getD_eq_getElem?_getD, List.append_assoc]
  rw [List.getElem?_append_right (by simp; omega), List.getElem?_append_left (by simp; omega)]
  simp [Nat.min_eq_left htop, List.getElem?_eq_getElem hj]

private theorem nl_facts {k : Nat} {c : Cells} {i : Nat} {xs : List Nat} {f : BitVec 64}
    (hi : i + 1 < (areaOf k c).W.length) :
    (areaOf k (nlCells k c i xs f)).n = (areaOf k c).n ∧
    (areaOf k (nlCells k c i xs f)).W.length = (areaOf k c).W.length ∧
    (areaOf k (nlCells k c i xs f)).b = (areaOf k c).b ∧
    (∀ d, (areaOf k (nlCells k c i xs f)).W.getD i d = c.LA.b + BitVec.ofNat 64 (8 * c.LA.n)) ∧
    (∀ d, (areaOf k (nlCells k c i xs f)).W.getD (i + 1) d = BitVec.ofNat 64 xs.length) ∧
    (∀ i', i' ≠ i → i' ≠ i + 1 → ∀ d,
      (areaOf k (nlCells k c i xs f)).W.getD i' d = (areaOf k c).W.getD i' d) := by
  have e : areaOf k (nlCells k c i xs f) = areaOf k (setW k (setW k c i (c.LA.b + BitVec.ofNat 64 (8 * c.LA.n)))
      (i + 1) (BitVec.ofNat 64 xs.length)) := rfl
  rw [e, areaOf_setW, areaOf_setW]
  refine ⟨rfl, by simp, rfl, fun d => ?_, fun d => ?_, fun i' h1 h2 d => ?_⟩
  · simp only [List.getD_eq_getElem?_getD]
    rw [List.getElem?_set_ne (by omega), List.getElem?_set_self (by omega)]; rfl
  · simp only [List.getD_eq_getElem?_getD]
    rw [List.getElem?_set_self (by simp; omega)]; rfl
  · simp only [List.getD_eq_getElem?_getD]
    rw [List.getElem?_set_ne (Ne.symm h2), List.getElem?_set_ne (Ne.symm h1)]

private theorem nl_IA_n {k : Nat} {c : Cells} {i : Nat} {xs : List Nat} {f : BitVec 64} :
    (nlCells k c i xs f).IA.n = c.IA.n := by
  show (setW k (setW k c i _) (i + 1) _).IA.n = c.IA.n
  rw [keep_setW.2.2.2.1, keep_setW.2.2.2.1]

private theorem nl_tr {k o : Nat} {c : Cells} {i : Nat} {xs : List Nat} {f : BitVec 64}
    (hi : o ≤ i ∧ i + 1 < o + blockWords k) (hroom : c.LA.n + xs.length ≤ c.LA.W.length)
    (hf : f.toNat ≤ c.fuel.toNat) :
    Tr k o c (nlCells k c i xs f) := by
  refine Tr.trans (Tr.trans (tr_setW (i := i) (v := c.LA.b + BitVec.ofNat 64 (8 * c.LA.n)) ⟨hi.1, by omega⟩)
    (tr_setW (i := i + 1) (v := BitVec.ofNat 64 xs.length) ⟨by omega, hi.2⟩)) ?_
  refine ⟨rfl, ?_, Area.Keep.refl _ _, Area.Keep.refl _ _, ?_⟩
  · show (setW k (setW k c i _) (i + 1) _).LA.Keep
      { c.LA with W := NatList.put c.LA.W c.LA.n xs, n := c.LA.n + xs.length } (fun _ => False)
    rw [setW_LA, setW_LA]
    exact ⟨rfl, NatList.put_length hroom, Nat.le_add_right _ _,
      fun j hj _ => put_lo (by omega) hj _⟩
  ·
    show f.toNat ≤ (setW k (setW k c i _) (i + 1) _).fuel.toNat
    rw [setW_fuel, setW_fuel]
    exact hf

private theorem nl_ok {k : Nat} {c : Cells} {i : Nat} {xs : List Nat} {f : BitVec 64} (h : c.OK)
    (hroom : c.LA.n + xs.length ≤ c.LA.W.length) : (nlCells k c i xs f).OK := by
  have h1 := ok_setW (k := k) (i := i + 1) (v := BitVec.ofNat 64 xs.length)
    (ok_setW (k := k) (i := i) (v := c.LA.b + BitVec.ofNat 64 (8 * c.LA.n)) h)
  refine ⟨⟨?_, ?_⟩, h1.2.1, h1.2.2⟩
  · show c.LA.n + xs.length ≤ (NatList.put c.LA.W c.LA.n xs).length
    rw [NatList.put_length hroom]; exact hroom
  · show c.LA.b.toNat + 8 * (NatList.put c.LA.W c.LA.n xs).length < 2 ^ 64
    rw [NatList.put_length hroom]; exact h.1.2

/-- A NATLIST member, read by `pi_natlist` into LISTBUF, its pointer and count at the row's two words. -/
theorem ost_natlist {x : OArgs} {kvs : List (String × Json)} {sn : Nat} {cc : Cells} {j : Nat} {key : String}
    (hk1 : 1 ≤ x.k) (hk5 : x.k ≤ 5) (hob : x.ob + blockWords x.k ≤ (areaOf x.k x.c).n) (h : OSt x kvs sn cc)
    (hj : j < (tabOf x.k).m) (hkey : Key.ofString key = keyOf x.k j) (hfree : sn.testBit j = false)
    (hvk : (rowOf x.k j).vk = 3) (xs : List Nat) (f : BitVec 64) (hxs : ∀ v ∈ xs, v < 2 ^ 64)
    (hroom : cc.LA.n + xs.length ≤ cc.LA.W.length) (hf : f.toNat ≤ cc.fuel.toNat) :
    OSt x (kvs ++ [(key, .arr (xs.map NatList.numJ))]) (sn ||| 2 ^ j)
      (nlCells x.k cc (x.ob + (rowOf x.k j).off) xs f) := by
  obtain ⟨-, -, -, hoff1, hwd, -, -, -, -⟩ := rows_ok x.k hk1 hk5 j hj
  have hwidth : width (rowOf x.k j) = 2 := by simp [width, hvk]
  obtain ⟨hn0, -, -⟩ := tr_area h.tr
  obtain ⟨hnl, -⟩ := area_ok (k := x.k) h.ok
  obtain ⟨hLn, hL64⟩ := h.ok.1
  have hi : x.ob + (rowOf x.k j).off + 1 < (areaOf x.k cc).W.length := by omega
  have hxs64 : xs.length < 2 ^ 64 := by omega
  obtain ⟨fn, -, -, g0, g1, gne⟩ := nl_facts (k := x.k) (c := cc) (xs := xs) (f := f) hi
  refine ost_step hk1 hk5 h hj hkey hfree ?_ (nl_tr ⟨by omega, by omega⟩ hroom hf) (nl_ok h.ok hroom) ?_ ?_ ?_
    (fst_natlist hk1 hk5 hob h.tr h.ok h.fr hj hfree hvk xs f hroom)
  · unfold ValAt
    rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left hvk]
    refine ⟨xs, rfl, ⟨?_, cc.LA.n, ?_, ?_, ?_⟩, cc.LA.n, ?_, ?_⟩
    · rw [g1, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hxs64]
    · rw [g0]; rfl
    · show cc.LA.n + xs.length ≤ (NatList.put cc.LA.W cc.LA.n xs).length
      rw [NatList.put_length hroom]; exact hroom
    · intro j' hj'
      show some xs[j'] = some (wn (NatList.put cc.LA.W cc.LA.n xs) (cc.LA.n + j'))
      have hv := hxs xs[j'] (List.getElem_mem hj')
      simp only [wn]
      rw [put_mid hLn hj', BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    · rw [g0]; rfl
    · show cc.LA.n + 1 * ((areaOf x.k (nlCells x.k cc (x.ob + (rowOf x.k j).off) xs f)).W.getD
        (x.ob + (rowOf x.k j).off + 1) 0#64).toNat ≤ cc.LA.n + xs.length
      rw [g1, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hxs64]; omega
  · intro _; exact fn
  · intro _; exact nl_IA_n
  · intro i' d hne
    exact gne i' (fun e => hne 0 (by omega) (by omega)) (fun e => hne 1 (by omega) (by omega)) d

/-- **The close's result**: the object read, its required bits seen, word 0 of the block written with the seen
bits: `ObjRes`. -/
theorem close_res {q : Rd} {x : OArgs} {c : Nat} {kvs : List (String × Json)} {sn : Nat} {cc : Cells}
    (hk1 : 1 ≤ x.k) (hk5 : x.k ≤ 5) (hob : x.ob + blockWords x.k ≤ (areaOf x.k x.c).n) (h : CInv q x c kvs sn cc)
    (hreq : sn &&& (tabOf x.k).req = (tabOf x.k).req) :
    ObjRes q x (x.p + BitVec.ofNat 64 (c + 1)) (setW x.k cc x.ob (BitVec.ofNat 64 sn)) := by
  obtain ⟨c_lt, nolf, val, st⟩ := h
  have hsn32 := ost_lt st
  obtain ⟨seen, stt, hdec, hsn⟩ := st.dec
  have hreq' : seen &&& (kindOf x.k).req = (kindOf x.k).req := by
    apply UInt32.toNat_inj.mp
    rw [UInt32.toNat_and, req_tab hk1 hk5, hsn]; exact hreq
  have hbw := bw_pos hk1 hk5
  obtain ⟨hn0, -, -⟩ := tr_area st.tr
  obtain ⟨hnl, -⟩ := area_ok (k := x.k) st.ok
  have hi : x.ob < (areaOf x.k cc).W.length := by omega
  have htr2 : Tr x.k x.ob cc (setW x.k cc x.ob (BitVec.ofNat 64 sn)) := tr_setW ⟨Nat.le_refl _, by omega⟩
  have hm' : Members x.k (setW x.k cc x.ob (BitVec.ofNat 64 sn)) x.ob sn kvs := by
    refine members_frame hk1 hk5 st.mem st.ok htr2 (fun j' hj' _ i _ d => ?_)
    obtain ⟨-, -, -, hoff1, -⟩ := rows_ok x.k hk1 hk5 j' hj'
    rw [areaOf_setW]
    simp only [List.getD_eq_getElem?_getD, List.getElem?_set_ne (by omega : x.ob ≠ x.ob + (rowOf x.k j').off + i)]
  have hw0 : wn (areaOf x.k (setW x.k cc x.ob (BitVec.ofNat 64 sn))).W x.ob = seen.toNat := by
    rw [areaOf_setW]
    simp only [wn, List.getD_eq_getElem?_getD, List.getElem?_set_self hi, Option.getD_some, BitVec.toNat_ofNat]
    rw [hsn]; exact Nat.mod_eq_of_lt (by omega)
  obtain ⟨kvs', val, hkr⟩ := val
  refine ⟨c + 1, .obj kvs', .obj kvs, (kindOf x.k).fin stt, rfl, by omega, nolf, ?_, objV_obj hk1 hk5 hkr, obj_ok hdec hreq',
    final_all hk1 hk5 hdec hm'.at hreq' hw0, Tr.trans st.tr htr2, ok_setW st.ok, fun h5 => ?_, fun h4 => ?_,
    fst_close hk1 hk5 hob st.tr st.ok st.fr hreq⟩
  · rw [NatList.line_drop_eq (by omega) nolf]; exact val
  · rw [areaOf_setW]; exact st.top1 h5
  · rw [keep_setW.2.2.2.1]; exact st.top2 h4

end ConLecheX86.Prove.F1.PlacedObj
