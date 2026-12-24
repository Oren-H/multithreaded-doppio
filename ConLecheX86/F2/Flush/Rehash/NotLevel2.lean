import ConLecheX86.F2.Flush.Rehash.NotExpr2
import ConLecheX86.FlushCone.Prove.Cap16.RehashW3Key

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open ConLecheX86.Model ConLecheX86.Prove.Store ConLecheX86.Prove.Store.GenVar
open ConLecheX86.Prove.Cap16

namespace ConLecheX86.F2.Flush.Rehash

/-- **The invariant's arena cut widens over a name node** (nothing written). -/
theorem ArenaCut2.extend_nw {st : Store} {a b sb : Nat} {us us' : List (BitVec 32)}
    (hA : ArenaCut2 (cutTo st a) a sb us us') (hab : a ≤ b)
    (hbelow : ∀ (q : Handle) (e : Entry), st.nodes[q]? = some e → q < a → q + e.node.units ≤ a)
    (hgap : ∀ (q : Handle) (e : Entry), st.nodes[q]? = some e → a ≤ q → q < b →
      (∀ n : NodeE, e.node ≠ .e n) ∧ ∀ l : NodeL, e.node ≠ .l l) :
    ArenaCut2 (cutTo st b) b sb us us' := by
  have hk : ∀ j, a ≤ j → us'.getD j 0 = us.getD j 0 := hA.high
  have hku : ∀ j, a ≤ j → u64At us' j = u64At us j := fun j hj =>
    u64At_congr (hk j hj) (hk (j + 1) (by omega))
  have hnar : ∀ (q : Handle) (v : Node), (cutTo st b).node? q = some v → q < a →
      (cutTo st a).node? q = some v := fun q v hv hq => cut_narrow hq hv
  refine
    { len := hA.len
      high := ?_
      low := ?_
      hdr := ?_
      w1 := ?_
      w3 := ?_
      chunk := ?_
      decl := ?_
      big := ?_
      hdrHi := ?_
      kids := ?_
      nodes := ?_ }
  · intro j hj; exact hk j (by omega)
  · intro j hj
    rcases Nat.lt_or_ge j a with h1 | h1
    · exact hA.low j h1
    · rw [hk j h1]; exact Or.inl rfl
  · intro q v hv
    rcases Nat.lt_or_ge q a with h1 | h1
    · exact hA.hdr q v (hnar q v hv h1)
    · exact hk q h1
  · intro q v hv hs
    rcases Nat.lt_or_ge q a with h1 | h1
    · exact hA.w1 q v (hnar q v hv h1) hs
    · exact hku _ (by omega)
  · intro q v hv hs
    rcases Nat.lt_or_ge q a with h1 | h1
    · exact hA.w3 q v (hnar q v hv h1) hs
    · exact hku _ (by omega)
  · intro q v hv hs j hj
    rcases Nat.lt_or_ge q a with h1 | h1
    · exact hA.chunk q v (hnar q v hv h1) hs j hj
    · exact hku _ (by omega)
  · intro q nm hv
    rcases Nat.lt_or_ge q a with h1 | h1
    · exact hA.decl q nm (hnar q _ hv h1)
    · exact hku _ (by omega)
  · intro q n hv hn
    rcases Nat.lt_or_ge q a with h1 | h1
    · exact hA.big q n (hnar q _ hv h1) hn
    · exact hku _ (by omega)
  · intro q v hv hs
    rcases Nat.lt_or_ge q a with h1 | h1
    · exact hA.hdrHi q v (hnar q v hv h1) hs
    · exact hk _ (by omega)
  · intro q v hv hs
    rcases Nat.lt_or_ge q a with h1 | h1
    · exact hA.kids q v (hnar q v hv h1) hs
    · exact ⟨hk _ (by omega), hk _ (by omega)⟩
  · intro q
    refine { cache2 := ?_, cache2lo := ?_, cache3 := ?_ }
    · intro n hv hs hlt
      obtain ⟨e, he, hen⟩ := cut_entry hv
      rcases Nat.lt_or_ge q a with h1 | h1
      · have hb := hbelow q e he h1
        have h6 : 6 ≤ e.node.units := by rw [hen]; exact units_ge_six_e hs
        exact (hA.nodes q).cache2 n (hnar q _ hv h1) hs (by ((try simp only [Handle] at *); omega))
      · exact absurd hen ((hgap q e he h1 (cut_lt hv)).1 n)
    · intro l hv hlt
      obtain ⟨e, he, hen⟩ := cut_entry hv
      rcases Nat.lt_or_ge q a with h1 | h1
      · have hb := hbelow q e he h1
        have h6 : e.node.units = 6 := by rw [hen]; exact units_l l
        exact (hA.nodes q).cache2lo l (hnar q _ hv h1) (by ((try simp only [Handle] at *); omega))
      · first
          | exact absurd hen ((hgap q e he h1 (cut_lt hv)).2 l)
          | exact absurd hen ((hgap q e he h1 (cut_lt hv)).1 _)
    · intro nm us0 hv hlt
      obtain ⟨e, he, hen⟩ := cut_entry hv
      rcases Nat.lt_or_ge q a with h1 | h1
      · have hb := hbelow q e he h1
        have h8 : e.node.units = 8 := by rw [hen]; exact units_const nm us0
        exact (hA.nodes q).cache3 nm us0 (hnar q _ hv h1) (by ((try simp only [Handle] at *); omega))
      · first
          | exact absurd hen ((hgap q e he h1 (cut_lt hv)).2 l)
          | exact absurd hen ((hgap q e he h1 (cut_lt hv)).1 _)

/-- **The invariant widens over a node that is neither an expression nor a level**, nothing written. -/
theorem ScanInv2.widen_nw {st : Store} {sb h c : Nat} {img0 img : StoreImg2} {g0 g : GenImg} {ent : Entry}
    (hs : ScanInv2 st sb h h img0 img g0 g) (hwf : st.WF2) (hP : st.nodes[h]? = some ent)
    (hc : c ≤ ent.node.units)
    (hk : (∀ n : NodeE, ent.node ≠ .e n) ∧ ∀ l : NodeL, ent.node ≠ .l l) :
    ScanInv2 st sb h (h + c) img0 img g0 g :=
  { hs with
    arena := by
      refine ArenaCut2.extend_nw hs.arena (Nat.le_add_right h c) hs.below ?_
      intro q e hq h1 h2
      rcases Nat.lt_or_ge h q with h3 | h3
      · exfalso
        have := hwf.apart h ent q e hP hq h3
        ((try simp only [Handle] at *); omega)
      · have hqh : q = h := by ((try simp only [Handle] at *); omega)
        rw [hqh, hP] at hq
        cases hq
        exact hk }

theorem key3_of_26 {v : Node} (h : tagOf v = 26) : genKey3 v = true := by
  cases v with
  | e e => cases e <;> simp only [tagOf] at h <;> omega
  | l l => cases l <;> simp only [tagOf] at h <;> omega
  | ls us => simp only [tagOf] at h; omega
  | n n => cases n <;> simp only [tagOf] at h <;> first | omega | rfl
  | s y => simp only [tagOf] at h; omega
  | bs y => simp only [tagOf] at h; omega

/-- The tags above a level's. -/
theorem tag_above {v : Node} (h : 20 < tagOf v) :
    tagOf v = 21 ∨ tagOf v = 28 ∨ tagOf v = 26 ∨ tagOf v = 24 ∨ tagOf v = 25 := by
  rcases v with ((_|_|_|_|_|_|_|_|_|_|_)|(_|_|_|_|_)|_|(_|_|_)|_|_) <;> simp_all [tagOf]

variable [XHost]

set_option maxHeartbeats 4000000 in
theorem r_notlevel {k : Nat} (hk : XInfixAt code2 k) (x : Args2) (R : SepProp) (ra : Int64)
    (t : MachineData) (img : StoreImg2) (g : GenImg) (h : Nat) (v : Node) :
    (cuts2 x R ra t).Region (capRehashC2.Outcome 16 x R ra t) (.notlevel img g h v) := by
  xenter hk
  obtain ⟨hregs, hinv, hv, hlt, ⟨hnra, hnrc⟩, h20⟩ := hpre
  obtain ⟨⟨hrsp, hsaved, hdf, hkept, hacc, hretok, hargs⟩, hrdi, hr8, hr9, hle, htiles⟩ := hregs
  have hargsF := hargs
  have haccF := hacc
  obtain ⟨hok, hcut, htiled, hz, hpsb, hpt, hsb64, hP2, hlimA, hlimL, hlimP, hlimG⟩ := hargs
  obtain ⟨entv, hentv, hnodev⟩ := node?_eq_some hv
  have h14 : s.regs.r14 = t.regs.r14 := hsaved.2.2.2.2.1
  have h15 : s.regs.r15 = t.regs.r15 := hsaved.2.2.2.2.2
  have htag : (BitVec.setWidth 32 s.regs.rcx.toBitVec).toNat = tagOf v :=
    tag32' hnrc (ConLecheX86.Prove.F10.B3.rd_tagOf_lt v)
  xrun hk
  ·
    rename_i hu
    have h21 : tagOf v = 21 := by
      rw [← htag, hu]
      decide
    xcut (Cut2.llist img g h v)
    · exact ⟨⟨⟨hrsp, hsaved, hdf, hkept, haccF, hretok, hargsF⟩, hrdi, hr8, hr9, hle, htiles⟩,
        hinv, hv, hlt, ⟨hnra, hnrc⟩, h21⟩
    · exact hm
    · exact room_lt (by omega)
  ·
    rename_i hu
    have h28 : tagOf v = 28 := by
      rw [← htag, hu]
      decide
    xcut (Cut2.tstr img g h v)
    · exact ⟨⟨⟨hrsp, hsaved, hdf, hkept, haccF, hretok, hargsF⟩, hrdi, hr8, hr9, hle, htiles⟩,
        hinv, hv, hlt, ⟨hnra, hnrc⟩, h28⟩
    · exact hm
    · exact room_lt (by omega)
  ·
    rename_i hu
    have h26 : tagOf v = 26 := by
      rw [← htag, hu]
      decide
    have hkey3 : genKey3 v = true := key3_of_26 h26
    have hkind : (∀ n : NodeE, v ≠ .e n) ∧ ∀ l : NodeL, v ≠ .l l :=
      not_expr_of_tag (Or.inr (Or.inr h26))
    have hu8 : entv.node.units = 8 := by rw [hnodev]; exact units_of_key3 hkey3
    have hinv6 : ScanInv2 x.st x.sb h (h + 6) x.img img x.g g :=
      ScanInv2.widen_nw hinv hok.1.wf2 hentv (by omega) (by rw [hnodev]; exact hkind)
    xcut (Cut2.w3key img g h v)
    · exact ⟨⟨⟨hrsp, hsaved, hdf, hkept, haccF, hretok, hargsF⟩, hrdi, hr8, hr9, hle, htiles⟩,
        hinv6, hv, hlt, ⟨hnra, hnrc⟩, hkey3, notLet_of_tag (by omega)⟩
    · exact hm
    · exact room_lt (by omega)
  ·
    rename_i hu
    have h24 : tagOf v = 24 := by
      rw [← htag, hu]
      decide
    obtain ⟨hfixed, hw3, hwords⟩ := name_facts (Or.inl h24)
    have hkind : (∀ n : NodeE, v ≠ .e n) ∧ ∀ l : NodeL, v ≠ .l l := not_expr_of_tag (Or.inl h24)
    have hu6 : v.units = 6 := by rw [units_not_small (not_small_of_tag (by omega)), hwords]
    have hinv6 : ScanInv2 x.st x.sb h (h + 6) x.img img x.g g :=
      ScanInv2.widen_nw hinv hok.1.wf2 hentv (by rw [hnodev, hu6]; exact Nat.le_refl 6) (by rw [hnodev]; exact hkind)
    xcut (Cut2.fix img g h 6 v)
    · refine ⟨⟨⟨hrsp, hsaved, hdf, hkept, haccF, hretok, hargsF⟩, hrdi, hr8, hr9, hle, htiles⟩,
        hinv6, ⟨hv, letBehindB_tag (by omega)⟩, hu6, hlt, ?_, hnrc, ?_, hfixed⟩
      · rw [hw3]
      · first | rfl | decide | simp
    · exact hm
    · exact room_lt (by omega)
  ·
    rename_i hu
    have h25 : tagOf v = 25 := by
      rw [← htag, hu]
      decide
    obtain ⟨hfixed, hw3, hwords⟩ := name_facts (Or.inr h25)
    have hkind : (∀ n : NodeE, v ≠ .e n) ∧ ∀ l : NodeL, v ≠ .l l := not_expr_of_tag (Or.inr (Or.inl h25))
    have hu6 : v.units = 6 := by rw [units_not_small (not_small_of_tag (by omega)), hwords]
    have hinv6 : ScanInv2 x.st x.sb h (h + 6) x.img img x.g g :=
      ScanInv2.widen_nw hinv hok.1.wf2 hentv (by rw [hnodev, hu6]; exact Nat.le_refl 6) (by rw [hnodev]; exact hkind)
    xcut (Cut2.fix img g h 6 v)
    · refine ⟨⟨⟨hrsp, hsaved, hdf, hkept, haccF, hretok, hargsF⟩, hrdi, hr8, hr9, hle, htiles⟩,
        hinv6, ⟨hv, letBehindB_tag (by omega)⟩, hu6, hlt, ?_, hnrc, ?_, hfixed⟩
      · rw [hw3]
      · first | rfl | decide | simp
    · exact hm
    · exact room_lt (by omega)
  ·
    exfalso
    have hne : ∀ n : Nat, n < 2 ^ 32 → (BitVec.setWidth 32 s.regs.rcx.toBitVec == BitVec.ofNat 32 n) = false →
        tagOf v ≠ n := fun n hn hq he => ne_of_beq_false hq
      (BitVec.eq_of_toNat_eq (by rw [htag, he, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hn]))
    rcases tag_above h20 with h | h | h | h | h
    · exact hne 21 (by decide) (by assumption) h
    · exact hne 28 (by decide) (by assumption) h
    · exact hne 26 (by decide) (by assumption) h
    · exact hne 24 (by decide) (by assumption) h
    · exact hne 25 (by decide) (by assumption) h

end ConLecheX86.F2.Flush.Rehash
