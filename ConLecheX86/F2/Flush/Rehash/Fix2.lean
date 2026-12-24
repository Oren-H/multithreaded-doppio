import ConLecheX86.F2.Flush.Rehash.Gen2
import ConLecheX86.F2.Flush.Rehash.Rd64
import ConLecheX86.FlushCone.Prove.Cap16.RehashFix
import ConLecheX86.FlushCone.Prove.Cap16.RehashW3Key

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open ConLecheX86.Model ConLecheX86.Prove.Store
open ConLecheX86.Prove.Cap16

namespace ConLecheX86.F2.Flush.Rehash

local macro "hom" : tactic => `(tactic| ((try simp only [Handle] at *); omega))

/-- **The arena cut moves over units `h + 6`, `h + 7` of a word-3 key node, with no write.** -/
theorem ArenaCut2.widen_k3 {st : Store} {sb h : Nat} {us0 us : List (BitVec 32)} {ent : Entry}
    (hwf : st.WF2) (hA : ArenaCut2 (cutTo st (h + 6)) (h + 6) sb us0 us)
    (hbelow : ∀ (q : Handle) (e : Entry), st.nodes[q]? = some e → q < h → q + e.node.units ≤ h)
    (hent : st.nodes[h]? = some ent) (hk3 : genKey3 ent.node = true) :
    ArenaCut2 (cutTo st (h + 8)) (h + 8) sb us0 us := by
  have hu8 : ent.node.units = 8 := units_of_key3 hk3
  have hnone : ∀ q : Nat, h < q → q < h + 8 → st.nodes[q]? = none := by
    intro q h1 h2
    cases hq : st.nodes[q]? with
    | none => rfl
    | some e =>
      exfalso
      have := hwf.apart h ent q e hent hq h1
      hom
  have he : ∀ q : Nat, (cutTo st (h + 8)).node? q = (cutTo st (h + 6)).node? q :=
    cutTo_widen_node? (by omega) (fun q h1 h2 => hnone q (by omega) h2)
  have hsplit : ∀ (q : Handle) (v : Node), (cutTo st (h + 8)).node? q = some v →
      ((q : Nat) < h ∧ ∃ e, st.nodes[q]? = some e ∧ e.node = v ∧ q + e.node.units ≤ h) ∨
        ((q : Nat) = h ∧ v = ent.node) := by
    intro q v hv
    obtain ⟨e, he', hen⟩ := cut_entry hv
    have hlt := cut_lt hv
    rcases Nat.lt_or_ge q h with h1 | h1
    · exact Or.inl ⟨h1, e, he', hen, hbelow q e he' h1⟩
    · rcases Nat.lt_or_ge h q with h2 | h2
      · rw [hnone q h2 hlt] at he'; cases he'
      · have hq : (q : Nat) = h := by hom
        refine Or.inr ⟨hq, ?_⟩
        rw [hq, hent] at he'
        cases he'
        exact hen.symm
  refine
    { len := hA.len
      high := fun j hj => hA.high j (by omega)
      low := ?_
      hdr := fun q v hv => hA.hdr q v ((he q).symm.trans hv)
      w1 := fun q v hv hs => hA.w1 q v ((he q).symm.trans hv) hs
      w3 := fun q v hv hs => hA.w3 q v ((he q).symm.trans hv) hs
      chunk := fun q v hv hs => hA.chunk q v ((he q).symm.trans hv) hs
      decl := fun q nm hv => hA.decl q nm ((he q).symm.trans hv)
      big := fun q n hv hn => hA.big q n ((he q).symm.trans hv) hn
      hdrHi := fun q v hv hs => hA.hdrHi q v ((he q).symm.trans hv) hs
      kids := fun q v hv hs => hA.kids q v ((he q).symm.trans hv) hs
      nodes := ?_ }
  · intro j hj
    rcases Nat.lt_or_ge j (h + 6) with h1 | h1
    · exact hA.low j h1
    · exact Or.inl (by rw [hA.high j h1])
  · intro q
    refine { cache2 := ?_, cache2lo := ?_, cache3 := ?_ }
    · intro n hv hs hlt
      have hn := (he q).symm.trans hv
      rcases hsplit q _ hv with ⟨h1, e, -, hen, hsp⟩ | ⟨h1, -⟩
      · have h6 := units_ge_six_e hs
        rw [hen] at hsp
        exact (hA.nodes q).cache2 n hn hs (by hom)
      · exact (hA.nodes q).cache2 n hn hs (by hom)
    · intro l hv hlt
      have hn := (he q).symm.trans hv
      rcases hsplit q _ hv with ⟨h1, e, -, hen, hsp⟩ | ⟨h1, hve⟩
      · have h6 := units_l l
        rw [hen] at hsp
        exact (hA.nodes q).cache2lo l hn (by hom)
      · rw [← hve] at hk3; simp [genKey3] at hk3
    · intro nm us1 hv hlt
      have hn := (he q).symm.trans hv
      rcases hsplit q _ hv with ⟨h1, e, -, hen, hsp⟩ | ⟨h1, hve⟩
      · have h8 := units_const nm us1
        rw [hen] at hsp
        exact (hA.nodes q).cache3 nm us1 hn (by hom)
      · rw [← hve] at hk3; simp [genKey3] at hk3

/-- The invariant's arena bound moves over a word-3 key node's word 3. -/
theorem ScanInv2.widen_k3 {st : Store} {sb h : Nat} {img0 img : StoreImg2} {g0 g : GenImg} {ent : Entry}
    (hs : ScanInv2 st sb h (h + 6) img0 img g0 g) (hwf : st.WF2) (hent : st.nodes[h]? = some ent)
    (hk3 : genKey3 ent.node = true) :
    ScanInv2 st sb h (h + 8) img0 img g0 g :=
  { hs with arena := ArenaCut2.widen_k3 hwf hs.arena hs.below hent hk3 }

variable [XHost]

set_option maxHeartbeats 4000000 in
/-- **The word-3 key arm**: `rsi = 8`, `rdx` = word 3 (units `h + 6`, `h + 7`), then the fixed hash. -/
theorem r_w3key {k : Nat} (hk : XInfixAt code2 k) (x : Args2) (R : SepProp) (ra : Int64) (t : MachineData)
    (img : StoreImg2) (g : GenImg) (h : Nat) (v : Node) :
    (cuts2 x R ra t).Region (capRehashC2.Outcome 16 x R ra t) (.w3key img g h v) := by
  xenter hk
  obtain ⟨hregs, hinv, hv, hlt, ⟨hnra, hnrc⟩, hk3, hnotlet⟩ := hpre
  obtain ⟨⟨hrsp, hsaved, hdf, hkept, hacc, hretok, hargs⟩, hrdi, hr8, hr9, hle, htiles⟩ := hregs
  have hargsF := hargs
  have haccF := hacc
  obtain ⟨hok, hcut, htiled, hz, hpsb, hpt, hsb64, hP2, hlimA, hlimL, hlimP, hlimG⟩ := hargs
  obtain ⟨⟨hwS, hwB, hwA, hwL, hwP, hwV⟩, hG⟩ := hacc
  have hwB' : RdOK s.regs.r15.toBitVec (4 * img.us.length) := by rw [hinv.arena.len]; exact hwB
  obtain ⟨entv, hentv, hnodev⟩ := node?_eq_some hv
  have hlen : img.us.length = x.st.cap := hinv.arena_ok.len
  have htop : x.st.top ≤ x.st.cap := hok.1.wf2.top_le
  have htopi : x.img.top = x.st.top := hok.1.top
  have hspan : h + entv.node.units ≤ x.P := Tiles2.le (Tiles2.at_node htiles hlt hentv)
  have hu8 : entv.node.units = 8 := by rw [hnodev]; exact units_of_key3 hk3
  have hj6 : s.regs.rdi.toBitVec.toNat + 6 < img.us.length := by rw [hrdi]; omega
  have hj7 : s.regs.rdi.toBitVec.toNat + 7 < img.us.length := by rw [hrdi]; omega
  have hfixed : genFixed v = true := key3_fixed hk3
  have hw3e : u64At x.img.us (h + 6) = genW3 v := (hok.2.2.fixW2 h v hv hfixed).2 hk3
  have hw3 : u64At img.us (h + 6) = genW3 v := by
    rw [u64At_congr (hinv.arena.high (h + 6) (by omega)) (hinv.arena.high (h + 6 + 1) (by omega))]
    exact hw3e
  have hinv8 : ScanInv2 x.st x.sb h (h + 8) x.img img x.g g :=
    ScanInv2.widen_k3 hinv hok.1.wf2 hentv (by rw [hnodev]; exact hk3)
  simp only [cutCells2, StoreCells2]
  xrun hk
  xcut (Cut2.fix img g h 8 v)
  · refine ⟨⟨⟨hrsp, hsaved, hdf, hkept, haccF, hretok, hargsF⟩, hrdi, hr8, hr9, hle, htiles⟩,
      hinv8, ⟨hv, letBehindB_notLet hnotlet⟩, (by rw [← hnodev]; exact hu8), hlt, ⟨?_, hnrc, ?_, hfixed⟩⟩
    · show img.us.getD (s.regs.rdi.toBitVec.toNat + 6 + 1) 0#32 ++ img.us.getD (s.regs.rdi.toBitVec.toNat + 6) 0#32
        = genW3 v
      rw [hrdi]
      exact hw3
    · first | rfl | decide | simp
  · simp only [cutCells2, StoreCells2]
    first
      | exact hm
      | xsep hm
  · exact room_lt (by omega)

set_option maxHeartbeats 4000000 in
/-- **The fixed hash**: `rax = ((rdx * HC) ^^^ word 1 ^^^ tag) * HC`, word 1 = units `h + 2`,
`h + 3`; then T_GEN's home slot. -/
theorem r_fix {k : Nat} (hk : XInfixAt code2 k) (x : Args2) (R : SepProp) (ra : Int64) (t : MachineData)
    (img : StoreImg2) (g : GenImg) (h sz : Nat) (v : Node) :
    (cuts2 x R ra t).Region (capRehashC2.Outcome 16 x R ra t) (.fix img g h sz v) := by
  xenter hk
  obtain ⟨hregs, hinv, ⟨hv, hnl⟩, hunits, hlt, ⟨hrdx, hrcx, hrsi, hfixed⟩⟩ := hpre
  obtain ⟨⟨hrsp, hsaved, hdf, hkept, hacc, hretok, hargs⟩, hrdi, hr8, hr9, hle, htiles⟩ := hregs
  have hargsF := hargs
  have haccF := hacc
  obtain ⟨hok, hcut, htiled, hz, hpsb, hpt, hsb64, hP2, hlimA, hlimL, hlimP, hlimG⟩ := hargs
  obtain ⟨⟨hwS, hwB, hwA, hwL, hwP, hwV⟩, hG⟩ := hacc
  have hwB' : RdOK s.regs.r15.toBitVec (4 * img.us.length) := by rw [hinv.arena.len]; exact hwB
  obtain ⟨entv, hentv, hnodev⟩ := node?_eq_some hv
  have hlen : img.us.length = x.st.cap := hinv.arena_ok.len
  have htop : x.st.top ≤ x.st.cap := hok.1.wf2.top_le
  have htopi : x.img.top = x.st.top := hok.1.top
  have hspan : h + entv.node.units ≤ x.P := Tiles2.le (Tiles2.at_node htiles hlt hentv)
  have hns : v.small = false := small_false_of_fixed hfixed
  have hu4 : 4 ≤ v.units := units_ge_four hns
  have hue : entv.node.units = sz := by rw [hnodev]; exact hunits
  have hj2 : s.regs.rdi.toBitVec.toNat + 2 < img.us.length := by rw [hrdi]; omega
  have hj3 : s.regs.rdi.toBitVec.toNat + 3 < img.us.length := by rw [hrdi]; omega
  have hvc : (cutTo x.st (h + sz)).node? h = some v := by
    rw [cutTo_node?, if_pos (show h < h + sz by omega)]
    exact hv
  have hw1 : u64At img.us (h + 2) = genW1 v := by
    rw [hinv.arena.w1 h v hvc hns]
    exact (hok.2.2.fixW2 h v hv hfixed).1
  have hrcx' : s.regs.rcx.toBitVec = BitVec.ofNat 64 (tagOf v) :=
    bv_of_toNat hrcx (tagOf_lt v)
  have hraxv : (s.regs.rdx.toBitVec * HC ^^^
      (img.us.getD (s.regs.rdi.toBitVec.toNat + 2 + 1) 0#32 ++ img.us.getD (s.regs.rdi.toBitVec.toNat + 2) 0#32)
      ^^^ s.regs.rcx.toBitVec) * HC = genH64 v :=
    fix_hash hrdx (by rw [hrdi]; exact hw1) hrcx' hfixed
  simp only [cutCells2, StoreCells2]
  xrun hk
  xatoms
  xcut (Cut2.gen img g h sz v)
  · refine ⟨⟨⟨hrsp, hsaved, hdf, hkept, haccF, hretok, hargsF⟩, hrdi, hr8, hr9, hle, htiles⟩,
      hinv, ⟨hv, hnl⟩, hunits, hlt, { rax := ?_, rdx := ?_, rsi := hrsi, inGen := inGen_of_fixed hfixed }⟩
    · rw [← hxv3]; exact hraxv
    · rw [← hxv1]; exact fix_slot hraxv hfixed
  · simp only [cutCells2, StoreCells2]
    xsep hm
  · exact gen_lt_arm

end ConLecheX86.F2.Flush.Rehash
