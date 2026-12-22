import ConLecheX86.F2.Flush.Rehash.Node2
import ConLecheX86.FlushCone.Prove.Cap16.RehashEdisp

open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open ConLecheX86.Model ConLecheX86.Prove.Store
open ConLecheX86.Prove.Cap16

namespace ConLecheX86.F2.Flush.Rehash

/-- **A bvar node passes the invariant**: it joins no table. -/
theorem ScanInv2.step_bvar {st : Store} {sb i sz b : Nat} {ent : Entry} {img0 img : StoreImg2} {g0 g : GenImg}
    (hs : ScanInv2 st sb i (i + sz) img0 img g0 g) (hwf : st.WF2) (hA : ArenaOK2 st img0.us)
    (hP : st.nodes[i]? = some ent) (hsz : ent.node.units = sz) (hb : ent.node = .e (.bvar b)) :
    ScanInv2 st sb (i + sz) (i + sz) img0 img g0 g := by
  have hsz1 : 1 ≤ sz := by have := Node.units_pos ent.node; omega
  have hnone : (cutTo st i).node? i = none := by
    simp [cutTo, ConLecheX86.Link.restrict_node?]
  have hagree : ∀ q : Nat, q ≠ i → (cutTo st (i + sz)).node? q = (cutTo st i).node? q :=
    fun q hq => cutTo_step_node?2 hwf hP hsz q hq
  have hat : (cutTo st (i + sz)).node? i = some ent.node := by
    unfold ConLecheX86.Model.Store.node?
    rw [cutTo_step_at hsz1 hP]
    rfl
  have hsame : ∀ v, (cutTo st (i + sz)).node? i = some v → v = ent.node := by
    intro v hv
    rw [hat] at hv
    exact (Option.some.inj hv).symm
  have hka : keyApp ent.node = none := by rw [hb]; rfl
  have hkl : keyLam ent.node = none := by rw [hb]; rfl
  have hkp : keyPi ent.node = none := by rw [hb]; rfl
  have hkg : inGen ent.node = false := by rw [hb]; rfl
  refine ScanInv2.step_tabled hs hwf hA hP hsz rfl rfl rfl rfl
    (HotOK.grow hs.tables.tapp hagree hnone (fun v hv => by rw [hsame v hv]; exact ConLecheX86.Hand.Prove.Store.HomeRange.keyAppL_none hka))
    (HotOK.grow hs.tables.tlam hagree hnone (fun v hv => by rw [hsame v hv]; exact hkl))
    (HotOK.grow hs.tables.tpi hagree hnone (fun v hv => by rw [hsame v hv]; exact hkp))
    (GenOK.grow hs.tables.tgen hagree hnone (fun v hv => by rw [hsame v hv]; exact hkg))
    ⟨rfl, rfl⟩ ⟨rfl, rfl⟩ ⟨rfl, rfl⟩ ⟨rfl, rfl⟩
    (fun hf => by rw [hb] at hf; cases hf)
    (fun hk => by rw [hb] at hk; cases hk)
    (fun n hn => by rw [hb] at hn; cases hn)
    (by rw [hb]; trivial) ?_
  exact
    { count_app := by
        rw [hs.room.count_app, kindCount, kindCount, nodeCount_step2 hwf hP hsz]
        simp [hka]
      count_lam := by
        rw [hs.room.count_lam, kindCount, kindCount, nodeCount_step2 hwf hP hsz]
        simp [hkl]
      count_pi := by
        rw [hs.room.count_pi, kindCount, kindCount, nodeCount_step2 hwf hP hsz]
        simp [hkp]
      count_gen := by
        rw [hs.room.count_gen, genCount, genCount, nodeCount_step2 hwf hP hsz]
        simp [hkg]
      limit_app := hs.room.limit_app
      limit_lam := hs.room.limit_lam
      limit_pi := hs.room.limit_pi
      limit_gen := hs.room.limit_gen }

theorem bvar_of_tag {v : Node} (h : tagOf v = 1) : ∃ b, v = .e (.bvar b) := by
  cases v with
  | e e => cases e <;> simp only [tagOf] at h <;> first | omega | exact ⟨_, rfl⟩
  | l l => cases l <;> simp only [tagOf] at h <;> omega
  | ls us => simp only [tagOf] at h; omega
  | n n => cases n <;> simp only [tagOf] at h <;> omega
  | s y => simp only [tagOf] at h; omega
  | bs y => simp only [tagOf] at h; omega

theorem key3_of_tag {v : Node} (h : tagOf v = 8 ∨ tagOf v = 11) : genKey3 v = true := by
  cases v with
  | e e => cases e <;> simp only [tagOf] at h <;> first | omega | rfl
  | l l => cases l <;> simp only [tagOf] at h <;> omega
  | ls us => simp only [tagOf] at h; omega
  | n n => cases n <;> simp only [tagOf] at h <;> omega
  | s y => simp only [tagOf] at h; omega
  | bs y => simp only [tagOf] at h; omega

variable [XHost]

set_option maxHeartbeats 4000000 in
theorem r_edisp {k : Nat} (hk : XInfixAt code2 k) (x : Args2) (R : SepProp) (ra : Int64) (t : MachineData)
    (img : StoreImg2) (g : GenImg) (h : Nat) (v : Node) :
    (cuts2 x R ra t).Region (capRehashC2.Outcome 16 x R ra t) (.edisp img g h v) := by
  xenter hk
  obtain ⟨hregs, hinv, hv, hlt, ⟨hnra, hnrc⟩, htle, hns⟩ := hpre
  obtain ⟨⟨hrsp, hsaved, hdf, hkept, hacc, hretok, hargs⟩, hrdi, hr8, hr9, hle, htiles⟩ := hregs
  have hargsF := hargs
  have haccF := hacc
  obtain ⟨hok, hcut, htiled, hz, hpsb, hpt, hsb64, hP2, hlimA, hlimL, hlimP, hlimG⟩ := hargs
  have htag : (BitVec.setWidth 32 s.regs.rcx.toBitVec).toNat = tagOf v :=
    tag32' hnrc (ConLecheX86.Prove.F10.B3.rd_tagOf_lt v)
  obtain ⟨entv, hentv, hnodev⟩ := node?_eq_some hv
  have hn5 : tagOf v ≠ 5 := fun h5 => by rw [small_of_tag (Or.inl h5)] at hns; cases hns
  have hn6 : tagOf v ≠ 6 := fun h6 => by rw [small_of_tag (Or.inr (Or.inl h6))] at hns; cases hns
  have hn7 : tagOf v ≠ 7 := fun h7 => by rw [small_of_tag (Or.inr (Or.inr h7))] at hns; cases hns
  xrun hk
  ·
    rename_i hu
    have h1t : tagOf v = 1 := by
      rw [← htag, hu]
      decide
    obtain ⟨b, hb⟩ := bvar_of_tag h1t
    have hsz : entv.node.units = 6 := by rw [hnodev, hb]; rfl
    have ht6 : Tiles2 x.st x.img.us (h + 6) x.P := by
      have := Tiles2.at_node htiles hlt hentv
      rwa [hsz] at this
    have hspan : h + 6 ≤ x.P := Tiles2.le ht6
    xcut (Cut2.next img g h 6)
    · refine ⟨⟨⟨hrsp, hsaved, hdf, hkept, haccF, hretok, hargsF⟩, hrdi, hr8, hr9, hle, htiles⟩,
        ScanInv2.step_bvar hinv hok.1.wf2 hok.1.arena hentv hsz (by rw [hnodev]; exact hb), ht6,
        (by decide), (by first | rfl | decide | simp), hlt⟩
    · exact hm
    · exact next_lt_room (by omega) hspan
  ·
    rename_i hu
    have h9 : tagOf v = 9 := by
      rw [← htag, hu]
      decide
    xcut (Cut2.natlit img g h v)
    · exact ⟨⟨⟨hrsp, hsaved, hdf, hkept, haccF, hretok, hargsF⟩, hrdi, hr8, hr9, hle, htiles⟩,
        hinv, hv, hlt, ⟨hnra, hnrc⟩, (by first | rfl | decide | simp),
        (by first | rfl | decide | simp), h9⟩
    · exact hm
    · exact room_lt (by omega)
  ·
    rename_i hu
    have h4 : tagOf v = 4 := by
      rw [← htag, hu]
      decide
    xcut (Cut2.const img g h v)
    · exact ⟨⟨⟨hrsp, hsaved, hdf, hkept, haccF, hretok, hargsF⟩, hrdi, hr8, hr9, hle, htiles⟩,
        hinv, hv, hlt, ⟨hnra, hnrc⟩, (by first | rfl | decide | simp), h4⟩
    · exact hm
    · exact room_lt (by omega)
  ·
    rename_i hu
    have h8 : tagOf v = 8 := by
      rw [← htag, hu]
      decide
    xcut (Cut2.w3key img g h v)
    · exact ⟨⟨⟨hrsp, hsaved, hdf, hkept, haccF, hretok, hargsF⟩, hrdi, hr8, hr9, hle, htiles⟩,
        hinv, hv, hlt, ⟨hnra, hnrc⟩, key3_of_tag (Or.inl h8)⟩
    · exact hm
    · exact room_lt (by omega)
  ·
    rename_i hu
    have h11 : tagOf v = 11 := by
      rw [← htag, hu]
      decide
    xcut (Cut2.w3key img g h v)
    · exact ⟨⟨⟨hrsp, hsaved, hdf, hkept, haccF, hretok, hargsF⟩, hrdi, hr8, hr9, hle, htiles⟩,
        hinv, hv, hlt, ⟨hnra, hnrc⟩, key3_of_tag (Or.inr h11)⟩
    · exact hm
    · exact room_lt (by omega)
  ·
    rename_i n1 _af n9 n4 n8 n11
    obtain ⟨hfixed, hw3, hwords⟩ := fix_facts htle (tag_ne_of htag n1 (by omega))
      (tag_ne_of htag n4 (by omega)) hn5 hn6 hn7
      (tag_ne_of htag n8 (by omega)) (tag_ne_of htag n9 (by omega))
      (tag_ne_of htag n11 (by omega))
    have hu6 : v.units = 6 := by rw [units_not_small hns, hwords]
    xcut (Cut2.fix img g h 6 v)
    · refine ⟨⟨⟨hrsp, hsaved, hdf, hkept, haccF, hretok, hargsF⟩, hrdi, hr8, hr9, hle, htiles⟩,
        hinv, hv, hu6, hlt, ?_, hnrc, ?_, hfixed⟩
      · rw [hw3]
      · first | rfl | decide | simp
    · exact hm
    · exact room_lt (by omega)

end ConLecheX86.F2.Flush.Rehash
