import ConLecheX86.F2.Flush.Rehash.Write2
import ConLecheX86.FlushCone.Prove.Cap16.RehashForced

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open ConLecheX86.Model ConLecheX86.Prove.Store
open ConLecheX86.Prove.Cap16

namespace ConLecheX86.F2.Flush.Rehash

local macro "hom" : tactic => `(tactic| ((try simp only [Handle] at *); omega))

theorem tag8 (u : BitVec 32) : (BitVec.setWidth 32 (BitVec.setWidth 8 u)).toNat = u.toNat % 256 := by
  simp [BitVec.toNat_setWidth]; omega

theorem expr_of_tag {v : Node} (h : tagOf v ≤ 11) : ∃ n, v = .e n := by
  cases v with
  | e e => exact ⟨e, rfl⟩
  | l l => cases l <;> simp [tagOf] at h
  | ls us => simp [tagOf] at h
  | n n => cases n <;> simp [tagOf] at h
  | s y => simp [tagOf] at h
  | bs y => simp [tagOf] at h

theorem not_small_of_tag {v : Node} (h : ¬ (tagOf v = 5 ∨ tagOf v = 6 ∨ tagOf v = 7)) : v.small = false := by
  cases hs : v.small
  · rfl
  · exact absurd (tag_of_small hs) h

/-- At the walk's handle: a node, whose tag byte is its tag, or a pad, whose tag byte is 0. -/
theorem node_or_pad {st : Store} {us : List (BitVec 32)} {h P : Nat} (ht : Tiles2 st us h P) (hlt : h < P)
    (ha : ArenaOK2 st us) :
    (st.nodes[h]? = none ∧ (us.getD h 0).toNat % 256 = 0) ∨
      (∃ ent, st.nodes[h]? = some ent ∧ (us.getD h 0).toNat % 256 = tagOf ent.node) := by
  cases hn : st.nodes[h]? with
  | none => exact Or.inl ⟨rfl, (Tiles2.at_pad ht hlt hn).2.1⟩
  | some ent => exact Or.inr ⟨ent, rfl, ha.tag_byte hn⟩

/-- **The forced decision at the node, from the two units' decisions** (an expression node that is not 12 bytes). -/
theorem nodeCut_expr {st : Store} {sb h : Nat} {us0 us' : List (BitVec 32)} {ent : Entry} {n : NodeE}
    (hent : st.nodes[h]? = some ent) (hn : ent.node = .e n)
    (hf4 : HalfCutF sb (us0.getD (h + 4) 0).toNat (us'.getD (h + 4) 0).toNat)
    (hf5 : HalfCutF sb (us0.getD (h + 5) 0).toNat (us'.getD (h + 5) 0).toNat) :
    NodeCutF2 (cutTo st (h + 6)) (h + 6) sb us0 us' h where
  cache2 := fun _ _ _ _ => by
    refine ⟨?_, ?_⟩
    · rw [u64At_low, u64At_low]; exact hf4
    · rw [u64At_high, u64At_high]; exact hf5
  cache2lo := fun l hv _ => by
    obtain ⟨e, he, hen⟩ := cut_entry hv
    rw [hent] at he; cases he
    rw [hn] at hen; cases hen
  cache3 := fun _ _ _ hlt => absurd hlt (Nat.lt_irrefl _)

/-- A unit decided by `cmpq %r9`: kept below the scratch base. -/
theorem halfF_keep {sb a : Nat} (h : a < sb) : HalfCutF sb a a := ⟨fun h' => absurd h' (by omega), fun _ => rfl⟩

/-- A unit decided by `cmpq %r9`: zeroed at or above the scratch base. -/
theorem halfF_zero {sb a : Nat} (h : sb ≤ a) : HalfCutF sb a 0 := ⟨fun _ => rfl, fun h' => absurd h' (by omega)⟩

theorem getD_set_ne32 {l : List (BitVec 32)} {i j : Nat} {x : BitVec 32} (h : i ≠ j) :
    (l.set i x).getD j 0#32 = l.getD j 0#32 := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_set_ne h]

theorem getD_set_self32 {l : List (BitVec 32)} {i : Nat} {x : BitVec 32} (h : i < l.length) :
    (l.set i x).getD i 0#32 = x := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_set_self h]

variable [XHost]

set_option maxHeartbeats 8000000 in
theorem r_node {k : Nat} (hk : XInfixAt code2 k) (x : Args2) (R : SepProp) (ra : Int64) (t : MachineData)
    (img : StoreImg2) (g : GenImg) (h : Nat) :
    (cuts2 x R ra t).Region (capRehashC2.Outcome 16 x R ra t) (.node img g h) := by
  xenter hk
  obtain ⟨⟨⟨hrsp, hsaved, hdf, hkept, hacc, hretok, hargs⟩, hrdi, hr8, hr9, hle, htiles⟩, hinv, hlt⟩ := hpre
  have hargsF := hargs
  have haccF := hacc
  obtain ⟨hok, hcut, htiled, hz, hpsb, hpt, hsb64, hP2, hlimA, hlimL, hlimP, hlimG⟩ := hargs
  obtain ⟨⟨hwS, hwB, hwA, hwL, hwP, hwV⟩, hG⟩ := hacc
  have hwB' : RdOK s.regs.r15.toBitVec (4 * img.us.length) := by rw [hinv.arena.len]; exact hwB
  have hK := hok.1.kept haccF.1
  have hlen : img.us.length = x.st.cap := hinv.arena_ok.len
  have htop : x.st.top ≤ x.st.cap := hok.1.wf2.top_le
  have hcap : x.st.cap ≤ 2 ^ 32 := hok.1.wf2.cap_le
  have htopi : x.img.top = x.st.top := hok.1.top
  have hj0 : s.regs.rdi.toBitVec.toNat < img.us.length := by rw [hrdi]; omega
  have hhigh : img.us.getD h 0#32 = x.img.us.getD h 0#32 := hinv.arena.high h (Nat.le_refl h)
  have htagN : (BitVec.setWidth 32 (BitVec.setWidth 8 (img.us.getD s.regs.rdi.toBitVec.toNat 0#32))).toNat
      = (x.img.us.getD h 0#32).toNat % 256 := by rw [hrdi, hhigh, tag8]
  have hcase : (x.st.nodes[h]? = none ∧ (x.img.us.getD h 0#32).toNat % 256 = 0) ∨
      (∃ ent, x.st.nodes[h]? = some ent ∧ (x.img.us.getD h 0#32).toNat % 256 = tagOf ent.node) :=
    node_or_pad htiles hlt hok.1.arena
  simp only [cutCells2, StoreCells2]
  xrun hk
  ·
    rename_i h0
    have hz0 : (x.img.us.getD h 0#32).toNat % 256 = 0 := by rw [← htagN, h0]; rfl
    have hn : x.st.nodes[h]? = none := by
      rcases hcase with ⟨hn, -⟩ | ⟨ent, hent, htg⟩
      · exact hn
      · exact absurd (htg ▸ hz0) (tagOf_ne_zero ent.node)
    xcut (Cut2.pad img g h)
    · exact ⟨⟨⟨hrsp, hsaved, hdf, hkept, haccF, hretok, hargsF⟩, hrdi, hr8, hr9, hle, htiles⟩, hinv, hn, hlt⟩
    · first
        | exact hm
        | (simp only [cutCells2, StoreCells2]; xsep hm)
    · exact room_lt (by omega)
  ·
    exfalso
    rename_i hne h1
    have h1' : (BitVec.setWidth 32 (BitVec.setWidth 8
        (img.us.getD s.regs.rdi.toBitVec.toNat 0#32))).toNat < 1 := by
      simpa [BitVec.ult] using h1
    have hne' : BitVec.setWidth 32 (BitVec.setWidth 8 (img.us.getD s.regs.rdi.toBitVec.toNat 0#32)) ≠ 0#32 := by
      simpa using hne
    apply hne'
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_ofNat]
    omega
  ·
    rename_i hne h1 h2
    have hne' : BitVec.setWidth 32 (BitVec.setWidth 8 (img.us.getD s.regs.rdi.toBitVec.toNat 0#32)) ≠ 0#32 := by
      simpa using hne
    have hgt : 11 < (x.img.us.getD h 0#32).toNat % 256 := by
      rw [← htagN]; simpa [BitVec.ult] using h2
    obtain ⟨ent, hent, htg⟩ : ∃ ent, x.st.nodes[h]? = some ent ∧
        (x.img.us.getD h 0#32).toNat % 256 = tagOf ent.node := by
      rcases hcase with ⟨-, hz0⟩ | hx
      · omega
      · exact hx
    have hv : x.st.node? h = some ent.node := by
      unfold ConLecheX86.Model.Store.node?; rw [hent]; rfl
    xcut (Cut2.notexpr img g h ent.node)
    · refine ⟨⟨⟨hrsp, hsaved, hdf, hkept, haccF, hretok, hargsF⟩, hrdi, hr8, hr9, hle, htiles⟩,
        hinv, hv, hlt, ⟨?_, ?_⟩, by rw [← htg]; exact hgt⟩
      · show BitVec.setWidth 64 (img.us.getD s.regs.rdi.toBitVec.toNat 0#32) = hdrAt x.img.us h
        rw [hrdi, hhigh]; rfl
      · rw [← htg, ← htagN]
        simp [BitVec.toNat_setWidth]
        omega
    · first
        | exact hm
        | (simp only [cutCells2, StoreCells2]; xsep hm)
    · exact room_lt (by omega)
  ·
    rename_i hne h1 h2 h3
    have hne' : BitVec.setWidth 32 (BitVec.setWidth 8 (img.us.getD s.regs.rdi.toBitVec.toNat 0#32)) ≠ 0#32 := by
      simpa using hne
    have hge1 : 1 ≤ (x.img.us.getD h 0#32).toNat % 256 := by
      rw [← htagN]
      rcases Nat.eq_zero_or_pos (BitVec.setWidth 32 (BitVec.setWidth 8
          (img.us.getD s.regs.rdi.toBitVec.toNat 0#32))).toNat with h0 | h0
      · exact absurd (BitVec.eq_of_toNat_eq (by rw [h0]; rfl)) hne'
      · exact h0
    have hle11 : (x.img.us.getD h 0#32).toNat % 256 ≤ 11 := by
      rw [← htagN]
      have h2' := h2
      simp only [BitVec.ult, decide_eq_false_iff_not, Nat.not_lt, BitVec.toNat_ofNat] at h2'
      omega
    have hbin : 5 ≤ (x.img.us.getD h 0#32).toNat % 256 ∧ (x.img.us.getD h 0#32).toNat % 256 ≤ 7 := by
      have h3' := h3
      simp only [BitVec.ult, decide_eq_false_iff_not, Nat.not_lt, BitVec.toNat_sub, BitVec.toNat_ofNat] at h3'
      rw [htagN] at h3'
      omega
    obtain ⟨ent, hent, htg⟩ : ∃ ent, x.st.nodes[h]? = some ent ∧
        (x.img.us.getD h 0#32).toNat % 256 = tagOf ent.node := by
      rcases hcase with ⟨-, hz0⟩ | hx
      · omega
      · exact hx
    have hv : x.st.node? h = some ent.node := by
      unfold ConLecheX86.Model.Store.node?; rw [hent]; rfl
    have hsm : ent.node.small = true := small_of_tag (by omega)
    xcut (Cut2.bin img g h ent.node)
    · refine ⟨⟨⟨hrsp, hsaved, hdf, hkept, haccF, hretok, hargsF⟩, hrdi, hr8, hr9, hle, htiles⟩,
        hinv, hv, hlt, ⟨?_, ?_⟩, hsm⟩
      · show BitVec.setWidth 64 (img.us.getD s.regs.rdi.toBitVec.toNat 0#32) = hdrAt x.img.us h
        rw [hrdi, hhigh]; rfl
      · rw [← htg, ← htagN]
        simp [BitVec.toNat_setWidth]
        omega
    · first
        | exact hm
        | (simp only [cutCells2, StoreCells2]; xsep hm)
    · exact room_lt (by omega)
  ·
    rename_i hne h1 h2 h3
    have hne' : BitVec.setWidth 32 (BitVec.setWidth 8 (img.us.getD s.regs.rdi.toBitVec.toNat 0#32)) ≠ 0#32 := by
      simpa using hne
    have hge1 : 1 ≤ (x.img.us.getD h 0#32).toNat % 256 := by
      rw [← htagN]
      rcases Nat.eq_zero_or_pos (BitVec.setWidth 32 (BitVec.setWidth 8
          (img.us.getD s.regs.rdi.toBitVec.toNat 0#32))).toNat with h0 | h0
      · exact absurd (BitVec.eq_of_toNat_eq (by rw [h0]; rfl)) hne'
      · exact h0
    have hle11 : (x.img.us.getD h 0#32).toNat % 256 ≤ 11 := by
      rw [← htagN]
      have h2' := h2
      simp only [BitVec.ult, decide_eq_false_iff_not, Nat.not_lt, BitVec.toNat_ofNat] at h2'
      omega
    have hnbin : ¬ (5 ≤ (x.img.us.getD h 0#32).toNat % 256 ∧ (x.img.us.getD h 0#32).toNat % 256 ≤ 7) := by
      have h3' := h3
      simp only [BitVec.ult, decide_eq_true_eq, BitVec.toNat_sub, BitVec.toNat_ofNat] at h3'
      rw [htagN] at h3'
      omega
    obtain ⟨ent, hent, htg⟩ : ∃ ent, x.st.nodes[h]? = some ent ∧
        (x.img.us.getD h 0#32).toNat % 256 = tagOf ent.node := by
      rcases hcase with ⟨-, hz0⟩ | hx
      · omega
      · exact hx
    have hv : x.st.node? h = some ent.node := by
      unfold ConLecheX86.Model.Store.node?; rw [hent]; rfl
    have htle : tagOf ent.node ≤ 11 := by omega
    obtain ⟨n, hn⟩ := expr_of_tag htle
    have hns : ent.node.small = false := not_small_of_tag (by omega)
    have hu6 : 6 ≤ ent.node.units := by
      rw [hn] at hns ⊢; exact units_ge_six_e hns
    have hspan : h + ent.node.units ≤ x.P := Tiles2.le (Tiles2.at_node htiles hlt hent)
    have hPc : x.P ≤ x.st.cap := by omega
    have hj4 : s.regs.rdi.toBitVec.toNat + 4 < img.us.length := by rw [hrdi]; omega
    have hj5 : s.regs.rdi.toBitVec.toNat + 5 < img.us.length := by rw [hrdi]; omega
    have hh2 : 2 ≤ h := (hok.1.wf2.span h ent hent).1
    have hhigh4 : img.us.getD (h + 4) 0#32 = x.img.us.getD (h + 4) 0#32 := hinv.arena.high _ (by omega)
    have hhigh5 : img.us.getD (h + 5) 0#32 = x.img.us.getD (h + 5) 0#32 := hinv.arena.high _ (by omega)
    have hvar : genVar ent.node = true → 2 ≤ genOff ent.node := fun hg => by
      rw [genOff_of_tag_expr htle hg]; omega
    have hkind : (∃ n, ent.node = .e n) ∨ (∃ l, ent.node = .l l) := Or.inl ⟨n, hn⟩
    have hw4 := hK.t1 (hn ▸ hv) (hn ▸ hns) hrdi
    have hw5 := hK.t2 (hn ▸ hv) (hn ▸ hns) hrdi
    xrun hk
    ·
      rename_i c4 c5
      have hc4 : (x.img.us.getD (h + 4) 0#32).toNat < x.sb := by
        have hc := c4
        simp only [BitVec.ult, decide_eq_true_eq, BitVec.toNat_setWidth, hr9, hrdi, hhigh4] at hc
        have hb := (x.img.us.getD (h + 4) 0#32).isLt
        omega
      have hc5 : (x.img.us.getD (h + 5) 0#32).toNat < x.sb := by
        have hc := c5
        simp only [BitVec.ult, decide_eq_true_eq, BitVec.toNat_setWidth, hr9, hrdi] at hc
        rw [hhigh5] at hc
        have hb := (x.img.us.getD (h + 5) 0#32).isLt
        omega
      have hlen' : (img.us).length = img.us.length := rfl
      have hf4 : HalfCutF x.sb (x.img.us.getD (h + 4) 0#32).toNat ((img.us).getD (h + 4) 0#32).toNat :=
        by rw [show (img.us).getD (h + 4) 0#32 = x.img.us.getD (h + 4) 0#32 from hhigh4]; exact halfF_keep hc4
      have hf5 : HalfCutF x.sb (x.img.us.getD (h + 5) 0#32).toNat ((img.us).getD (h + 5) 0#32).toNat :=
        by rw [show (img.us).getD (h + 5) 0#32 = x.img.us.getD (h + 5) 0#32 from hhigh5]; exact halfF_keep hc5
      have hinv' := ScanInv2.write_big (us' := img.us) hinv hok.1.wf2 hh2 hent hu6 hns hlen' (fun j _ _ => rfl)
        hf4 hf5 hkind hvar (nodeCut_expr hent hn hf4 hf5)
      xcut (Cut2.edisp { img with us := img.us } g h ent.node)
      · refine ⟨⟨⟨hrsp, hsaved, hdf, hkept, haccF, hretok, hargsF⟩, hrdi, hr8, hr9, hle, htiles⟩,
          hinv', hv, hlt, ⟨?_, ?_⟩, htle, hns⟩
        · show BitVec.setWidth 64 (img.us.getD s.regs.rdi.toBitVec.toNat 0#32) = hdrAt x.img.us h
          rw [hrdi, hhigh]; rfl
        · rw [← htg, ← htagN]
          simp [BitVec.toNat_setWidth]
          omega
      · simp only [cutCells2, StoreCells2]
        (try rw [hrdi] at hm)
        first
          | exact hm
          | xsep hm
      · exact room_lt (by omega)
    ·
      rename_i c4 c5
      have hc4 : (x.img.us.getD (h + 4) 0#32).toNat < x.sb := by
        have hc := c4
        simp only [BitVec.ult, decide_eq_true_eq, BitVec.toNat_setWidth, hr9, hrdi, hhigh4] at hc
        have hb := (x.img.us.getD (h + 4) 0#32).isLt
        omega
      have hc5 : x.sb ≤ (x.img.us.getD (h + 5) 0#32).toNat := by
        have hc := c5
        simp only [BitVec.ult, decide_eq_false_iff_not, Nat.not_lt, BitVec.toNat_setWidth, hr9, hrdi] at hc
        rw [hhigh5] at hc
        have hb := (x.img.us.getD (h + 5) 0#32).isLt
        omega
      have hlen' : (img.us.set (h + 5) 0#32).length = img.us.length := List.length_set
      have hf4 : HalfCutF x.sb (x.img.us.getD (h + 4) 0#32).toNat ((img.us.set (h + 5) 0#32).getD (h + 4) 0#32).toNat :=
        by rw [show (img.us.set (h + 5) 0#32).getD (h + 4) 0#32 = x.img.us.getD (h + 4) 0#32 from (getD_set_ne32 (by omega)).trans hhigh4]; exact halfF_keep hc4
      have hf5 : HalfCutF x.sb (x.img.us.getD (h + 5) 0#32).toNat ((img.us.set (h + 5) 0#32).getD (h + 5) 0#32).toNat :=
        by rw [show (img.us.set (h + 5) 0#32).getD (h + 5) 0#32 = 0#32 from getD_set_self32 (by omega)]; exact halfF_zero hc5
      have hinv' := ScanInv2.write_big (us' := img.us.set (h + 5) 0#32) hinv hok.1.wf2 hh2 hent hu6 hns hlen' (fun j _ h5 => getD_set_ne32 (Ne.symm h5))
        hf4 hf5 hkind hvar (nodeCut_expr hent hn hf4 hf5)
      xcut (Cut2.edisp { img with us := img.us.set (h + 5) 0#32 } g h ent.node)
      · refine ⟨⟨⟨hrsp, hsaved, hdf, hkept, haccF, hretok, hargsF⟩, hrdi, hr8, hr9, hle, htiles⟩,
          hinv', hv, hlt, ⟨?_, ?_⟩, htle, hns⟩
        · show BitVec.setWidth 64 (img.us.getD s.regs.rdi.toBitVec.toNat 0#32) = hdrAt x.img.us h
          rw [hrdi, hhigh]; rfl
        · rw [← htg, ← htagN]
          simp [BitVec.toNat_setWidth]
          omega
      · simp only [cutCells2, StoreCells2]
        (try rw [hrdi] at hm)
        first
          | exact hm
          | xsep hm
      · exact room_lt (by omega)
    ·
      rename_i c4 c5
      have hc4 : x.sb ≤ (x.img.us.getD (h + 4) 0#32).toNat := by
        have hc := c4
        simp only [BitVec.ult, decide_eq_false_iff_not, Nat.not_lt, BitVec.toNat_setWidth, hr9, hrdi, hhigh4] at hc
        have hb := (x.img.us.getD (h + 4) 0#32).isLt
        omega
      have hc5 : (x.img.us.getD (h + 5) 0#32).toNat < x.sb := by
        have hc := c5
        simp only [BitVec.ult, decide_eq_true_eq, BitVec.toNat_setWidth, hr9, hrdi] at hc
        rw [getD_set_ne32 (by omega)] at hc
        rw [hhigh5] at hc
        have hb := (x.img.us.getD (h + 5) 0#32).isLt
        omega
      have hlen' : (img.us.set (h + 4) 0#32).length = img.us.length := List.length_set
      have hf4 : HalfCutF x.sb (x.img.us.getD (h + 4) 0#32).toNat ((img.us.set (h + 4) 0#32).getD (h + 4) 0#32).toNat :=
        by rw [show (img.us.set (h + 4) 0#32).getD (h + 4) 0#32 = 0#32 from getD_set_self32 (by omega)]; exact halfF_zero hc4
      have hf5 : HalfCutF x.sb (x.img.us.getD (h + 5) 0#32).toNat ((img.us.set (h + 4) 0#32).getD (h + 5) 0#32).toNat :=
        by rw [show (img.us.set (h + 4) 0#32).getD (h + 5) 0#32 = x.img.us.getD (h + 5) 0#32 from (getD_set_ne32 (by omega)).trans hhigh5]; exact halfF_keep hc5
      have hinv' := ScanInv2.write_big (us' := img.us.set (h + 4) 0#32) hinv hok.1.wf2 hh2 hent hu6 hns hlen' (fun j h4 _ => getD_set_ne32 (Ne.symm h4))
        hf4 hf5 hkind hvar (nodeCut_expr hent hn hf4 hf5)
      xcut (Cut2.edisp { img with us := img.us.set (h + 4) 0#32 } g h ent.node)
      · refine ⟨⟨⟨hrsp, hsaved, hdf, hkept, haccF, hretok, hargsF⟩, hrdi, hr8, hr9, hle, htiles⟩,
          hinv', hv, hlt, ⟨?_, ?_⟩, htle, hns⟩
        · show BitVec.setWidth 64 (img.us.getD s.regs.rdi.toBitVec.toNat 0#32) = hdrAt x.img.us h
          rw [hrdi, hhigh]; rfl
        · rw [← htg, ← htagN]
          simp [BitVec.toNat_setWidth]
          omega
      · simp only [cutCells2, StoreCells2]
        (try rw [hrdi] at hm)
        first
          | exact hm
          | xsep hm
      · exact room_lt (by omega)
    ·
      rename_i c4 c5
      have hc4 : x.sb ≤ (x.img.us.getD (h + 4) 0#32).toNat := by
        have hc := c4
        simp only [BitVec.ult, decide_eq_false_iff_not, Nat.not_lt, BitVec.toNat_setWidth, hr9, hrdi, hhigh4] at hc
        have hb := (x.img.us.getD (h + 4) 0#32).isLt
        omega
      have hc5 : x.sb ≤ (x.img.us.getD (h + 5) 0#32).toNat := by
        have hc := c5
        simp only [BitVec.ult, decide_eq_false_iff_not, Nat.not_lt, BitVec.toNat_setWidth, hr9, hrdi] at hc
        rw [getD_set_ne32 (by omega)] at hc
        rw [hhigh5] at hc
        have hb := (x.img.us.getD (h + 5) 0#32).isLt
        omega
      have hlen' : ((img.us.set (h + 4) 0#32).set (h + 5) 0#32).length = img.us.length := by simp only [List.length_set]
      have hf4 : HalfCutF x.sb (x.img.us.getD (h + 4) 0#32).toNat (((img.us.set (h + 4) 0#32).set (h + 5) 0#32).getD (h + 4) 0#32).toNat :=
        by rw [show ((img.us.set (h + 4) 0#32).set (h + 5) 0#32).getD (h + 4) 0#32 = 0#32 from (getD_set_ne32 (by omega)).trans (getD_set_self32 (by omega))]; exact halfF_zero hc4
      have hf5 : HalfCutF x.sb (x.img.us.getD (h + 5) 0#32).toNat (((img.us.set (h + 4) 0#32).set (h + 5) 0#32).getD (h + 5) 0#32).toNat :=
        by rw [show ((img.us.set (h + 4) 0#32).set (h + 5) 0#32).getD (h + 5) 0#32 = 0#32 from getD_set_self32 (by simp only [List.length_set]; omega)]; exact halfF_zero hc5
      have hinv' := ScanInv2.write_big (us' := (img.us.set (h + 4) 0#32).set (h + 5) 0#32) hinv hok.1.wf2 hh2 hent hu6 hns hlen' (fun j h4 h5 => (getD_set_ne32 (Ne.symm h5)).trans (getD_set_ne32 (Ne.symm h4)))
        hf4 hf5 hkind hvar (nodeCut_expr hent hn hf4 hf5)
      xcut (Cut2.edisp { img with us := (img.us.set (h + 4) 0#32).set (h + 5) 0#32 } g h ent.node)
      · refine ⟨⟨⟨hrsp, hsaved, hdf, hkept, haccF, hretok, hargsF⟩, hrdi, hr8, hr9, hle, htiles⟩,
          hinv', hv, hlt, ⟨?_, ?_⟩, htle, hns⟩
        · show BitVec.setWidth 64 (img.us.getD s.regs.rdi.toBitVec.toNat 0#32) = hdrAt x.img.us h
          rw [hrdi, hhigh]; rfl
        · rw [← htg, ← htagN]
          simp [BitVec.toNat_setWidth]
          omega
      · simp only [cutCells2, StoreCells2]
        (try rw [hrdi] at hm)
        first
          | exact hm
          | xsep hm
      · exact room_lt (by omega)

end ConLecheX86.F2.Flush.Rehash
