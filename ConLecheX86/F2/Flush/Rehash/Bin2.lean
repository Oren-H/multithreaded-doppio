import ConLecheX86.F2.Flush.Rehash.Put2

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open ConLecheX86.Model ConLecheX86.Prove.Store
open ConLecheX86.Prove.Cap16

namespace ConLecheX86.F2.Flush.Rehash

/-- `cmpl %eax, %edx; cmovbl %eax, %edx; leal 3(%rdx), %edx; cmpl %edi, %edx`: the end of the younger child against the
node's own handle. Both children lie below the node, so the sum does not wrap to it. -/
theorem behind_test {a b h : Nat} {d : BitVec 32} {r : BitVec 64} (ha : a < h) (hb : b < h) (hh : h < 2 ^ 32)
    (hr : r.toNat = h)
    (hd : d = if (BitVec.ofNat 32 b).ult (BitVec.ofNat 32 a) = true then BitVec.ofNat 32 a else BitVec.ofNat 32 b) :
    (BitVec.setWidth 32 (BitVec.setWidth 64 d + 3#64) = BitVec.setWidth 32 r) ↔ max a b + 3 = h := by
  have h1 : (BitVec.ofNat 32 a).toNat = a := by rw [BitVec.toNat_ofNat]; omega
  have h2 : (BitVec.ofNat 32 b).toNat = b := by rw [BitVec.toNat_ofNat]; omega
  have hdn : d.toNat = max a b := by
    rw [hd, BitVec.ult_eq_decide, h1, h2]
    simp only [decide_eq_true_eq]
    split
    · rw [h1]; omega
    · rw [h2]; omega
  have hl : (BitVec.setWidth 32 (BitVec.setWidth 64 d + 3#64)).toNat = (max a b + 3) % 2 ^ 32 := by
    rw [BitVec.toNat_setWidth, BitVec.toNat_add, BitVec.toNat_setWidth, hdn, show (3#64).toNat = 3 from rfl]
    omega
  have hrr : (BitVec.setWidth 32 r).toNat = h := by rw [BitVec.toNat_setWidth, hr]; omega
  constructor
  · intro he
    have hx := congrArg BitVec.toNat he
    rw [hl, hrr] at hx
    omega
  · intro he
    apply BitVec.eq_of_toNat_eq
    rw [hl, hrr]
    omega

/-- **A node that stands right behind its younger child passes the invariant**: no table takes it. -/
theorem ScanInv2.step_behind {st : Store} {sb i : Nat} {ent : Entry} {img0 img : StoreImg2} {g0 g : GenImg}
    (hs : ScanInv2 st sb i (i + 3) img0 img g0 g) (hwf : st.WF2) (hA : ArenaOK2 st img0.us)
    (hP : st.nodes[i]? = some ent) (hsm : ent.node.small = true) (hb : placeApp ent.node = i) :
    ScanInv2 st sb (i + 3) (i + 3) img0 img g0 g := by
  have hsz : ent.node.units = 3 := units_small hsm
  have hnone : (cutTo st i).node? i = none := by
    simp [cutTo, ConLecheX86.Link.restrict_node?]
  have hagree : ∀ q : Nat, q ≠ i → (cutTo st (i + 3)).node? q = (cutTo st i).node? q :=
    fun q hq => cutTo_step_node?2 hwf hP hsz q hq
  have hat : (cutTo st (i + 3)).node? i = some ent.node := by
    unfold ConLecheX86.Model.Store.node?
    rw [cutTo_step_at (by omega) hP]
    rfl
  have hsame : ∀ v, (cutTo st (i + 3)).node? i = some v → v = ent.node := by
    intro v hv
    rw [hat] at hv
    exact (Option.some.inj hv).symm
  have hpl : ∀ v, (cutTo st (i + 3)).node? i = some v → i = placeApp v := fun v hv => by rw [hsame v hv, hb]
  obtain ⟨hkg, hfx, hvr, hnl⟩ : inGen ent.node = false ∧ genFixed ent.node = false ∧ genVar ent.node = false ∧
      (∀ n, ent.node ≠ .e (.natLit n)) := by
    cases hn : ent.node with
    | e e => rw [hn] at hsm; cases e <;> first | exact ⟨rfl, rfl, rfl, fun _ h => by cases h⟩ | (simp [Node.small] at hsm)
    | l l => rw [hn] at hsm; simp [Node.small] at hsm
    | ls us => rw [hn] at hsm; simp [Node.small] at hsm
    | n n => rw [hn] at hsm; simp [Node.small] at hsm
    | s y => rw [hn] at hsm; simp [Node.small] at hsm
    | bs y => rw [hn] at hsm; simp [Node.small] at hsm
  refine ScanInv2.step_tabled hs hwf hA hP hsz rfl rfl rfl rfl
    (hs.tables.tapp.grow hagree hnone (fun v hv => Or.inr (hpl v hv)))
    (hs.tables.tlam.grow hagree hnone (fun v hv => Or.inr (hpl v hv)))
    (hs.tables.tpi.grow hagree hnone (fun v hv => Or.inr (hpl v hv)))
    (GenOKx.grow hs.tables.tgen hagree hnone (fun v hv => Or.inl (by rw [hsame v hv]; exact hkg)))
    ⟨rfl, rfl⟩ ⟨rfl, rfl⟩ ⟨rfl, rfl⟩ ⟨rfl, rfl⟩ (fun h => by rw [hfx] at h; cases h) (fun h => by rw [hvr] at h; cases h)
    (fun n h _ => absurd h (hnl n)) ?_ ⟨rfl, rfl⟩ ?_
  · cases hn : ent.node with
    | e e => rw [hn] at hsm; cases e <;> first | trivial | (simp [Node.small] at hsm)
    | l l => rw [hn] at hsm; simp [Node.small] at hsm
    | ls us => rw [hn] at hsm; simp [Node.small] at hsm
    | n n => rw [hn] at hsm; simp [Node.small] at hsm
    | s y => rw [hn] at hsm; simp [Node.small] at hsm
    | bs y => rw [hn] at hsm; simp [Node.small] at hsm
  · exact
      { count_app := by rw [hs.room.count_app, enterCount_behind hwf hP hsz hb]
        count_lam := by rw [hs.room.count_lam, enterCount_behind hwf hP hsz hb]
        count_pi := by rw [hs.room.count_pi, enterCount_behind hwf hP hsz hb]
        count_gen := by
          rw [hs.room.count_gen, genEnterCount_other hwf hP hsz (Or.inl hkg)]
        limit_app := hs.room.limit_app
        limit_lam := hs.room.limit_lam
        limit_pi := hs.room.limit_pi
        limit_gen := hs.room.limit_gen }

variable [XHost]

set_option maxHeartbeats 4000000 in
/-- **The 12-byte dispatch**: size 3 units; a node right behind its younger child is passed, any other goes to its hot arm.
Nothing is written. -/
theorem r_bin {k : Nat} (hk : XInfixAt code2 k) (x : Args2) (R : SepProp) (ra : Int64) (t : MachineData)
    (img : StoreImg2) (g : GenImg) (h : Nat) (v : Node) :
    (cuts2 x R ra t).Region (capRehashC2.Outcome 16 x R ra t) (.bin img g h v) := by
  xenter hk
  obtain ⟨hregs, hinv, hv, hlt, ⟨hnra, hnrc⟩, hsm⟩ := hpre
  obtain ⟨⟨hrsp, hsaved, hdf, hkept, hacc, hretok, hargs⟩, hrdi, hr8, hr9, hle, htiles⟩ := hregs
  have hargsF := hargs
  have haccF := hacc
  obtain ⟨hok, -⟩ := hargs
  have htag : (BitVec.setWidth 32 s.regs.rcx.toBitVec).toNat = tagOf v :=
    tag32' hnrc (ConLecheX86.Prove.F10.B3.rd_tagOf_lt v)
  obtain ⟨entv, hentv, hnodev⟩ := node?_eq_some hv
  have hsm' : entv.node.small = true := by rw [hnodev]; exact hsm
  have hinv3 := ScanInv2.widen_small hinv hok.1.wf2 hentv hsm'
  have hlen : img.us.length = x.st.cap := hinv.arena_ok.len
  have hspan0 := hok.1.wf2.span h entv hentv
  have hu3' : entv.node.units = 3 := units_small hsm'
  have htop : x.st.top ≤ x.st.cap := hok.1.wf2.top_le
  have hcap : x.st.cap ≤ 2 ^ 32 := hok.1.wf2.cap_le
  have hh32 : h < 2 ^ 32 := by ((try simp only [Handle] at *); omega)
  have hj2 : s.regs.rdi.toBitVec.toNat + 2 < img.us.length := by rw [hrdi]; ((try simp only [Handle] at *); omega)
  have hj1 : s.regs.rdi.toBitVec.toNat + 1 < img.us.length := by rw [hrdi]; ((try simp only [Handle] at *); omega)
  obtain ⟨⟨hwS, hwB, hwA, hwL, hwP, hwV⟩, hG⟩ := hacc
  have hwB' : RdOK s.regs.r15.toBitVec (4 * img.us.length) := by rw [hinv.arena.len]; exact hwB
  have hfields : FieldsOK2 img.us h v := by
    have hfv := (hinv.arena_at entv hentv).2
    rwa [hnodev] at hfv
  obtain ⟨a, b, hkidsv, hplace, hu1, hu2⟩ := place_of_fields hsm hfields
  have hkid : ∀ c ∈ v.kids, c < h := Store.WF.kids_lt hok.1.wf hv
  have ha : a < h := hkid a (by rw [hkidsv]; simp)
  have hb : b < h := hkid b (by rw [hkidsv]; simp)
  simp only [cutCells2, StoreCells2, HotCellsLam2, HotCellsPi2, HotCellsApp2, HotCells]
  have htst := behind_test (r := s.regs.rdi.toBitVec) ha hb hh32 hrdi rfl
  rw [← hu1, ← hu2, ← hplace, ← hrdi] at htst
  xrun hk
  ·
    rename_i hu
    have hbeh : placeApp entv.node = h := by rw [hnodev]; exact (htst.mp hu).trans hrdi
    have hrest := Tiles2.at_node htiles hlt hentv
    rw [hu3'] at hrest
    xcut (Cut2.next img g h 3)
    · exact ⟨⟨⟨hrsp, hsaved, hdf, hkept, haccF, hretok, hargsF⟩, hrdi, hr8, hr9, hle, htiles⟩,
        ScanInv2.step_behind hinv3 hok.1.wf2 hok.1.arena hentv hsm' hbeh, hrest, (by decide),
        (by first | rfl | decide | simp), hlt⟩
    · simp only [cutCells2, StoreCells2, HotCellsLam2, HotCellsPi2, HotCellsApp2, HotCells]
      xsep hm
    · exact next_lt_room (by omega) (Tiles2.le hrest)
  ·
    rename_i hnbu hu
    have hnb : placeApp v ≠ h := fun e => (beq_eq_false_iff_ne.mp hnbu) (htst.mpr (e.trans hrdi.symm))
    have h6 : tagOf v = 6 := by
      rw [← htag, hu]
      decide
    xcut (Cut2.lam img g h v)
    · exact ⟨⟨⟨hrsp, hsaved, hdf, hkept, haccF, hretok, hargsF⟩, hrdi, hr8, hr9, hle, htiles⟩,
        hinv3, hv, hlt, ⟨hnrc, hnb⟩, (by first | rfl | decide | simp), h6⟩
    · simp only [cutCells2, StoreCells2, HotCellsLam2, HotCellsPi2, HotCellsApp2, HotCells]
      xsep hm
    · exact room_lt (by omega)
  ·
    rename_i hnbu hu1 hu
    have hnb : placeApp v ≠ h := fun e => (beq_eq_false_iff_ne.mp hnbu) (htst.mpr (e.trans hrdi.symm))
    have h7 : tagOf v = 7 := by
      rw [← htag, hu]
      decide
    xcut (Cut2.pi img g h v)
    · exact ⟨⟨⟨hrsp, hsaved, hdf, hkept, haccF, hretok, hargsF⟩, hrdi, hr8, hr9, hle, htiles⟩,
        hinv3, hv, hlt, ⟨hnrc, hnb⟩, (by first | rfl | decide | simp), h7⟩
    · simp only [cutCells2, StoreCells2, HotCellsLam2, HotCellsPi2, HotCellsApp2, HotCells]
      xsep hm
    · exact room_lt (by omega)
  ·
    rename_i hnbu n6 n7
    have hnb : placeApp v ≠ h := fun e => (beq_eq_false_iff_ne.mp hnbu) (htst.mpr (e.trans hrdi.symm))
    have h5 : tagOf v = 5 := by
      have hne6 := tag_ne_of htag n6 (by omega)
      have hne7 := tag_ne_of htag n7 (by omega)
      rcases tag_of_small hsm with h | h | h
      · exact h
      · exact absurd h hne6
      · exact absurd h hne7
    xcut (Cut2.app img g h v)
    · exact ⟨⟨⟨hrsp, hsaved, hdf, hkept, haccF, hretok, hargsF⟩, hrdi, hr8, hr9, hle, htiles⟩,
        hinv3, hv, hlt, ⟨hnrc, hnb⟩, (by first | rfl | decide | simp), h5⟩
    · simp only [cutCells2, StoreCells2, HotCellsLam2, HotCellsPi2, HotCellsApp2, HotCells]
      xsep hm
    · exact room_lt (by omega)

end ConLecheX86.F2.Flush.Rehash
