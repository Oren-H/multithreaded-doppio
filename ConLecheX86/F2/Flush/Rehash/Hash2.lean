import ConLecheX86.F2.Flush.Rehash.Var2

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open ConLecheX86.Model ConLecheX86.Prove.Store ConLecheX86.Prove.Store.GenVar
open ConLecheX86.Prove.Cap16

namespace ConLecheX86.F2.Flush.Rehash

local macro "hom" : tactic => `(tactic| ((try simp only [Handle] at *); omega))

/-- **The arena cut moves from unit `h + 6` to the end of the node at `h`, with no write**, for a node of at
least six units that is neither a level nor a const (the units it passes are no cache unit of `NodeCutF2`). -/
theorem ArenaCut2.widen_e6 {st : Store} {sb h : Nat} {us0 us : List (BitVec 32)} {ent : Entry}
    (hwf : st.WF2) (hA : ArenaCut2 (cutTo st (h + 6)) (h + 6) sb us0 us)
    (hbelow : ∀ (q : Handle) (e : Entry), st.nodes[q]? = some e → q < h → q + e.node.units ≤ h)
    (hent : st.nodes[h]? = some ent) (h6 : 6 ≤ ent.node.units) (hnl : ∀ l : NodeL, ent.node ≠ .l l)
    (hnc : ∀ nm us1 : Handle, ent.node ≠ .e (.const nm us1)) :
    ArenaCut2 (cutTo st (h + ent.node.units)) (h + ent.node.units) sb us0 us := by
  have hnone : ∀ q : Nat, h < q → q < h + ent.node.units → st.nodes[q]? = none := by
    intro q h1 h2
    cases hq : st.nodes[q]? with
    | none => rfl
    | some e =>
      exfalso
      have := hwf.apart h ent q e hent hq h1
      hom
  have he : ∀ q : Nat, (cutTo st (h + ent.node.units)).node? q = (cutTo st (h + 6)).node? q :=
    cutTo_widen_node? (by omega) (fun q h1 h2 => hnone q (by omega) h2)
  have hsplit : ∀ (q : Handle) (v : Node), (cutTo st (h + ent.node.units)).node? q = some v →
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
      · exact absurd hve.symm (hnl l)
    · intro nm us1 hv hlt
      have hn := (he q).symm.trans hv
      rcases hsplit q _ hv with ⟨h1, e, -, hen, hsp⟩ | ⟨h1, hve⟩
      · have h8 := units_const nm us1
        rw [hen] at hsp
        exact (hA.nodes q).cache3 nm us1 hn (by hom)
      · exact absurd hve.symm (hnc nm us1)

/-- The invariant's arena bound moves from `h + 6` to the end of such a node. -/
theorem ScanInv2.widen_e6 {st : Store} {sb h : Nat} {img0 img : StoreImg2} {g0 g : GenImg} {ent : Entry}
    (hs : ScanInv2 st sb h (h + 6) img0 img g0 g) (hwf : st.WF2) (hent : st.nodes[h]? = some ent)
    (h6 : 6 ≤ ent.node.units) (hnl : ∀ l : NodeL, ent.node ≠ .l l)
    (hnc : ∀ nm us1 : Handle, ent.node ≠ .e (.const nm us1)) :
    ScanInv2 st sb h (h + ent.node.units) img0 img g0 g :=
  { hs with arena := ArenaCut2.widen_e6 hwf hs.arena hs.below hent h6 hnl hnc }

variable [XHost]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
/-- One step of the chunk hash. -/
theorem r_vhash {k : Nat} (hk : XInfixAt code2 k) (x : Args2) (R : SepProp) (ra : Int64) (t : MachineData)
    (img : StoreImg2) (g : GenImg) (h sz q e j : Nat) (v : Node) :
    (cuts2 x R ra t).Region (capRehashC2.Outcome 16 x R ra t) (.vhash img g h sz q e j v) := by
  xenter hk
  obtain ⟨hregs, hinv, ⟨hv, hnl⟩, hunits, hlt,
    ⟨hrax, hrdx, hr11, hr10, hrsi, hends, hvar, hoff, hlo, heven, hhi, hsmall⟩⟩ := hpre
  obtain ⟨⟨hrsp, hsaved, hdf, hkept, hacc, hretok, hargs⟩, hrdi, hr8, hr9, hle, htiles⟩ := hregs
  have hargsF := hargs
  have haccF := hacc
  obtain ⟨⟨hwS, hwB, hwA, hwL, hwP, hwV⟩, hG⟩ := hacc
  obtain ⟨hok, hcut, htiled, hz, hpsb, hpt, hsb64, hP2, hlimA, hlimL, hlimP, hlimG⟩ := hargs
  have hwB' : RdOK s.regs.r15.toBitVec (4 * img.us.length) := by rw [hinv.arena.len]; exact hwB
  have hlen : img.us.length = x.st.cap := hinv.arena_ok.len
  have htop : x.st.top ≤ x.st.cap := hok.1.wf2.top_le
  have htopi : x.img.top = x.st.top := hok.1.top
  obtain ⟨entv, hentv, hnodev⟩ := node?_eq_some hv
  have hspan : h + entv.node.units ≤ x.P := Tiles2.le (Tiles2.at_node htiles hlt hentv)
  have hue : entv.node.units = sz := by rw [hnodev]; exact hunits
  have hns : v.small = false := small_false_of_var hvar
  have hsz : sz = 2 * v.words := by rw [← hunits]; exact units_not_small hns
  have hvs := var_span hvar
  have hklpos : 0 < (genKeyWords v).length := var_klen_pos hvar
  have hkl : e = q + 2 + 2 * (genKeyWords v).length := by omega
  have hj1 : s.regs.rdx.toBitVec.toNat + 1 < img.us.length := by rw [hrdx]; omega
  have hjk : (j - (q + 2)) / 2 < (genKeyWords v).length := by omega
  have hkey : ChunkKeyAt2 x.img.us h v := hok.2.2.key2 h v hv hvar
  have hword : img.us.getD (j + 1) 0#32 ++ img.us.getD j 0#32 =
      (genKeyWords v).getD ((j - (q + 2)) / 2) 0#64 := by
    have hk' := hkey ((j - (q + 2)) / 2) hjk
    rw [show h + 2 * (genOff v + 1 + (j - (q + 2)) / 2) = j from by omega] at hk'
    rw [← hk']
    exact u64At_congr (hinv.arena.high j (by omega)) (hinv.arena.high (j + 1) (by omega))
  have hr10' : s.regs.r10.toBitVec = 11400714819323198485#64 := hr10
  simp only [cutCells2, StoreCells2]
  xrun hk
  ·
    have hne : ¬ (s.regs.rdx.toBitVec + 2#64 = s.regs.r11.toBitVec) := by
      first
        | (have hb : (s.regs.rdx.toBitVec + 2#64 == s.regs.r11.toBitVec) = false := by assumption
           simpa using hb)
        | assumption
    have hj2 : j + 2 < e := by
      have h1 : (s.regs.rdx.toBitVec + 2#64).toNat ≠ s.regs.r11.toBitVec.toNat := fun hc =>
        hne (BitVec.eq_of_toNat_eq hc)
      simp only [BitVec.toNat_add, BitVec.toNat_ofNat, hrdx, hr11] at h1
      omega
    have hr1 := hrax.step hjk
    rw [hrdx, hword, hr10']
    obtain ⟨c, hc⟩ : ∃ c, (s.regs.rax.toBitVec ^^^ (genKeyWords v).getD ((j - (q + 2)) / 2) 0#64) * 11400714819323198485#64 = c := ⟨_, rfl⟩
    rw [hc] at hr1 ⊢
    xcut (Cut2.vhash img g h sz q e (j + 2) v)
    · refine ⟨⟨⟨hrsp, hsaved, hdf, hkept, haccF, hretok, hargsF⟩, hrdi, hr8, hr9, hle, htiles⟩,
        hinv, ⟨hv, hnl⟩, hunits, hlt,
        { rax := ?_, rdx := ?_, r11 := hr11, r10 := hr10, rsi := hrsi, ends := hends, isVar := hvar,
          off := hoff, lo := by omega, even := by omega, hi := hj2, small := hsmall }⟩
      · rw [show (j + 2 - (q + 2)) / 2 = (j - (q + 2)) / 2 + 1 from by omega]; exact hr1
      · have hq1 : (s.regs.rdx.toBitVec + 2#64).toNat = j + 2 := by
          simp only [BitVec.toNat_add, BitVec.toNat_ofNat, hrdx]
          omega
        exact hq1
    · first
        | exact hm
        | (simp only [cutCells2, StoreCells2] at hm ⊢
           first
             | exact hm
             | xsep hm)
        | (simp only [cutCells2, StoreCells2]
           xsep hm)
    · unfold MH MW
      omega
  ·
    have heq : s.regs.rdx.toBitVec + 2#64 = s.regs.r11.toBitVec := by
      first
        | assumption
        | (have hb : (s.regs.rdx.toBitVec + 2#64 == s.regs.r11.toBitVec) = true := by assumption
           simpa using hb)
    have hj2 : j + 2 = e := by
      have h1 : (s.regs.rdx.toBitVec + 2#64).toNat = s.regs.r11.toBitVec.toNat := by rw [heq]
      simp only [BitVec.toNat_add, BitVec.toNat_ofNat, hrdx, hr11] at h1
      omega
    have hr1 := (hrax.step hjk).done (by omega)
    rw [hrdx, hword, hr10', hr1]
    xcut (Cut2.vhashed img g h sz q e v)
    · exact ⟨⟨⟨hrsp, hsaved, hdf, hkept, haccF, hretok, hargsF⟩, hrdi, hr8, hr9, hle, htiles⟩,
        hinv, ⟨hv, hnl⟩, hunits, hlt, { rax := rfl, rsi := hrsi, ends := hends, isVar := hvar, off := hoff, hiq := by omega, small := hsmall }⟩
    · first
        | exact hm
        | (simp only [cutCells2, StoreCells2] at hm ⊢
           first
             | exact hm
             | xsep hm)
        | (simp only [cutCells2, StoreCells2]
           xsep hm)
    · omega

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
/-- Behind the chunk's hash: its high half is the slot word's; the arena bound moves to the node's end. -/
theorem r_vhashed {k : Nat} (hk : XInfixAt code2 k) (x : Args2) (R : SepProp) (ra : Int64) (t : MachineData)
    (img : StoreImg2) (g : GenImg) (h sz q e : Nat) (v : Node) :
    (cuts2 x R ra t).Region (capRehashC2.Outcome 16 x R ra t) (.vhashed img g h sz q e v) := by
  xenter hk
  obtain ⟨hregs, hinv, ⟨hv, hnl⟩, hunits, hlt, ⟨hrax, hrsi, hends, hvar, hoff, hiq, hsmall⟩⟩ := hpre
  obtain ⟨⟨hrsp, hsaved, hdf, hkept, hacc, hretok, hargs⟩, hrdi, hr8, hr9, hle, htiles⟩ := hregs
  have hargsF := hargs
  have haccF := hacc
  obtain ⟨hok, hcut, htiled, hz, hpsb, hpt, hsb64, hP2, hlimA, hlimL, hlimP, hlimG⟩ := hargs
  obtain ⟨entv, hentv, hnodev⟩ := node?_eq_some hv
  have hue : entv.node.units = sz := by rw [hnodev]; exact hunits
  have hns : v.small = false := small_false_of_var hvar
  have hsz : sz = 2 * v.words := by rw [← hunits]; exact units_not_small hns
  have hvs := var_span hvar
  have hklpos : 0 < (genKeyWords v).length := var_klen_pos hvar
  xrun hk
  rw [hrax, hash32_reg_var hvar]
  have hinvg : ScanInv2 x.st x.sb h (h + sz) x.img img x.g g := by
    rcases var_cases hvar with ⟨n, hvn, hn⟩ | ⟨ls, hvn⟩ | ⟨y, hvn⟩ | ⟨b, hvn⟩
    · have hq6 : q = h + 6 := by rw [hvn] at hoff; exact hoff
      rw [hq6] at hinv
      have h6 : 6 ≤ entv.node.units := by omega
      have hw := ScanInv2.widen_e6 hinv hok.1.wf2 hentv h6
        (fun l hl => by rw [hnodev, hvn] at hl; cases hl)
        (fun nm us1 hc => by rw [hnodev, hvn] at hc; cases hc)
      rw [hue] at hw
      exact hw
    · have hq0 : q = h := by rw [hvn] at hoff; exact hoff
      rw [hq0] at hinv
      exact ScanInv2.widen_nw hinv hok.1.wf2 hentv (by omega)
        ⟨fun n hc => (by rw [hnodev, hvn] at hc; cases hc), fun l hc => (by rw [hnodev, hvn] at hc; cases hc)⟩
    · have hq0 : q = h := by rw [hvn] at hoff; exact hoff
      rw [hq0] at hinv
      exact ScanInv2.widen_nw hinv hok.1.wf2 hentv (by omega)
        ⟨fun n hc => (by rw [hnodev, hvn] at hc; cases hc), fun l hc => (by rw [hnodev, hvn] at hc; cases hc)⟩
    · have hq0 : q = h := by rw [hvn] at hoff; exact hoff
      rw [hq0] at hinv
      exact ScanInv2.widen_nw hinv hok.1.wf2 hentv (by omega)
        ⟨fun n hc => (by rw [hnodev, hvn] at hc; cases hc), fun l hc => (by rw [hnodev, hvn] at hc; cases hc)⟩
  xcut (Cut2.gen img g h sz v)
  · refine ⟨⟨⟨hrsp, hsaved, hdf, hkept, haccF, hretok, hargsF⟩, hrdi, hr8, hr9, hle, htiles⟩,
      hinvg, ⟨hv, hnl⟩, hunits, hlt, { rax := hrax, rdx := ?_, rsi := hrsi, inGen := inGen_of_var hvar }⟩
    have hlt32 := hash32_lt v
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  · first
      | exact hm
      | (simp only [cutCells2, StoreCells2] at hm ⊢
         first
           | exact hm
           | xsep hm)
      | (simp only [cutCells2, StoreCells2]
         xsep hm)
  · unfold MH MW
    omega

end ConLecheX86.F2.Flush.Rehash
