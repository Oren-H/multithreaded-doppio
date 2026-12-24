import ConLecheX86.F2.Flush.Rehash.Gen2

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open ConLecheX86.Model ConLecheX86.Prove.Store
open ConLecheX86.Prove.Cap16
open ConLecheX86.Prove.Store.GenVar
open ConLecheX86.Hand.Prove.Store.HotSeq (placeOf left left_succ left_low4 left_above left_lo)

namespace ConLecheX86.F2.Flush.Rehash

variable [XHost]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
/-- T_GEN's probe: an occupied slot sends the walk on, an empty one takes the node. -/
theorem r_gprobe {k : Nat} (hk : XInfixAt code2 k) (x : Args2) (R : SepProp) (ra : Int64) (t : MachineData)
    (img : StoreImg2) (g : GenImg) (h sz d : Nat) (v : Node) :
    (cuts2 x R ra t).Region (capRehashC2.Outcome 16 x R ra t) (.gprobe img g h sz d v) := by
  xenter hk
  obtain ⟨hregs, hinv, ⟨hv, hnl⟩, hwords, hlt, ⟨hrax, hr11, hrdx, hrsi, hrcx, hinGen, hmiss⟩⟩ := hpre
  obtain ⟨⟨hrsp, hsaved, hdf, hkept, hacc, hretok, hargs⟩, hrdi, hr8, hr9, hle, htiles⟩ := hregs
  have hargsF := hargs
  have haccF := hacc
  obtain ⟨hok, hcut, htiled, hz, hpsb, hpt, hsb64, hP1, hlimA, hlimL, hlimP, hlimG⟩ := hargs
  obtain ⟨⟨hwS, hwB, hwA, hwL, hwP, hwV⟩, hG⟩ := hacc
  obtain ⟨entv, hentv, hrestv⟩ : ∃ e, x.st.nodes[h]? = some e ∧ Tiles2 x.st x.img.us (h + e.node.units) x.P := by
    obtain ⟨e, he, -⟩ := node?_eq_some hv
    exact ⟨e, he, Tiles2.at_node htiles hlt he⟩
  have hnodev : entv.node = v := by
    have hv' := hv
    rw [ConLecheX86.Model.Store.node?, hentv] at hv'
    simpa using hv'
  have hspan : h + sz ≤ x.P := by
    have hts := Tiles2.le hrestv
    rw [hnodev, hwords] at hts
    exact hts
  have hbase : g.base = x.g.base := hinv.tables.base_gen.1
  have hlg : g.lg = x.g.lg := hinv.tables.base_gen.2
  have hn : g.n = x.g.n := by unfold GenImg.n; rw [hlg]
  have hG' : WrOK x.g.base (8 * x.g.n) := hG
  have hwT : WrOK s.regs.r11.toBitVec (8 * g.n) := by rw [hr11, hbase, hn]; exact hG'
  have hlgp : 1 ≤ g.lg := hinv.tables.tgen.lg_pos
  have hlgl : g.lg ≤ 56 := hinv.tables.tgen.lg_le
  have hslen : g.slots.length = g.n := hinv.tables.tgen.len
  have hwl : g.way v d < g.n := g.way_lt v d
  have hn56 : g.n ≤ 2 ^ 56 := by
    unfold GenImg.n
    exact Nat.pow_le_pow_right (by omega) hlgl
  have hix : s.regs.rax.toBitVec.toNat / 8 = g.way v d := by omega
  have hcap : x.st.top ≤ x.st.cap := hok.1.wf2.top_le
  have hcap32 : x.st.cap ≤ 2 ^ 32 := hok.1.wf2.cap_le
  have htop : x.img.top = x.st.top := hok.1.top
  have hh32 : h < 2 ^ 32 := by omega
  have hh1 : 1 ≤ h := by
    have hs := (hok.1.wf2.span h entv hentv).1
    simp only [Handle] at hs
    omega
  simp only [cutCells2, StoreCells2, GenCells]
  rw [← hr11]
  have hd32 := hinv.tables.tgen.seqLen_lt
  have hreg : Unit → BitVec.setWidth 32 s.regs.rcx.toBitVec - 1#32 = left (d + 1) := fun _ => by rw [hrcx]; exact left_succ d
  clear hrcx
  have hocc : g.slot (g.way v d) ≠ 0#64 → d + 1 < g.seqLen ∧ ∀ e, e < d + 1 → g.slot (g.way v e) ≠ 0#64 := by
    intro hnz
    have hall : ∀ e, e < d + 1 → g.slot (g.way v e) ≠ 0#64 := by
      intro e he
      rcases Nat.lt_or_ge e d with h1 | h1
      · exact hmiss e h1
      · obtain rfl : e = d := by omega
        exact hnz
    exact ⟨hinv.tables.tgen.next_lt hall, hall⟩
  xrun hk
  ·
    have hnz : (g.slots.getD (s.regs.rax.toBitVec.toNat / 8) 0#64 == 0#64) = false := by with_reducible assumption
    obtain ⟨hd1, hall⟩ := hocc (by
      intro h0
      unfold GenImg.slot at h0
      rw [hix, h0] at hnz
      exact absurd hnz (by decide))
    have hc := hreg ()
    have h16' : BitVec.setWidth 8 (BitVec.setWidth 32 s.regs.rcx.toBitVec - 1#32) &&& 7#8 = 0#8 := by with_reducible assumption
    rw [hc] at h16'
    have h16 := (left_low4 _).mp h16'
    xcut (Cut2.gfar img g h sz d v)
    · refine ⟨⟨⟨hrsp, hsaved, hdf, hkept, haccF, hretok, hargsF⟩, hrdi, hr8, hr9, hle, htiles⟩, hinv, ⟨hv, hnl⟩, hwords, hlt,
        ⟨hrax, hr11⟩, { rdx := hrdx, rsi := hrsi, rcx := (zext32_32 _).trans hc, inGen := hinGen, pos := Nat.succ_pos d, ends := h16, lt := hd1, miss := hall }⟩
    · rw [hr11] at hm
      first
        | exact hm
        | (simp only [cutCells2, StoreCells2, GenCells] at hm ⊢
           first
             | exact hm
             | xsep hm)
        | (simp only [cutCells2, StoreCells2, GenCells]
           xsep hm)
    · exact room_lt (by omega)
  ·
    have hzz : g.slots.getD (s.regs.rax.toBitVec.toNat / 8) 0#64 = 0#64 := by with_reducible assumption
    have hz0 : g.slot (g.way v d) = 0#64 := by
      show g.slots.getD _ 0#64 = 0#64
      rw [← hix, hzz]
    have hwfc : (cutTo x.st h).WF :=
      cutTo_wf2 hok.1.wf2 hinv.below (by omega) hh1
    have hszn : entv.node.units = sz := by rw [hnodev, hwords]
    have hsz1 : 1 ≤ sz := by
      have h2 := units_ge_three v
      omega
    obtain ⟨hkav, hklv, hkpv⟩ := keys_of_inGen hinGen
    have hcg : genEnterCount x.st (h + sz) = genEnterCount x.st h + 1 :=
      genEnterCount_one hok.1.wf2 hentv hszn (by rw [hnodev]; exact hinGen) (by rw [hnodev]; exact hnl)
    have hmono : genEnterCount x.st (h + sz) ≤ genEnterCount x.st x.P := genEnterCount_mono hspan
    have hlimg : g.count < g.limit := by
      have hc := hinv.room.count_gen
      have hl := hinv.room.limit_gen
      omega
    have hca : enterCount x.st (h + sz) keyApp = enterCount x.st h keyApp :=
      enterCount_other hok.1.wf2 hentv hszn (by rw [hnodev]; exact hkav)
    have hcl : enterCount x.st (h + sz) keyLam = enterCount x.st h keyLam :=
      enterCount_other hok.1.wf2 hentv hszn (by rw [hnodev]; exact hklv)
    have hcp : enterCount x.st (h + sz) keyPi = enterCount x.st h keyPi :=
      enterCount_other hok.1.wf2 hentv hszn (by rw [hnodev]; exact hkpv)
    have hat : (cutTo x.st (h + sz)).node? h = some v := by
      rw [cutTo_node?, if_pos (show h < h + sz by omega)]
      exact hv
    have hagree : ∀ q : Handle, (q : Nat) ≠ h →
        (cutTo x.st (h + sz)).node? q = (cutTo x.st h).node? q :=
      fun q hq => cutTo_step_node?2 (st := x.st) hok.1.wf2 hentv hszn q hq
    have hnone : (cutTo x.st h).node? h = none := by
      simp [cutTo, ConLecheX86.Link.restrict_node?]
    have hsame : ∀ v', (cutTo x.st (h + sz)).node? h = some v' → v' = v := by
      intro v' hv'
      rw [hat] at hv'
      exact (Option.some.inj hv').symm
    have hput : GenOKx (cutTo x.st (h + sz)) (g.put (g.way v d) (slotWord v h)) := by
      refine GenOKx.put_fix hinv.tables.tgen hwfc hinGen ?_ (by rw [cutTo_top]; omega) hz0
        (fun e he => hmiss e he) hlimg
      intro q
      rw [cutTo_top]
      by_cases hq : (q : Nat) = h
      · have hqh : q = h := hq
        rw [if_pos hq, hqh]
        exact hat
      · rw [if_neg hq]
        exact hagree q hq
    have hroom : RoomOK2 x.st (h + sz) x.img img x.g (g.put (g.way v d) (slotWord v h)) :=
      { count_app := by rw [hca]; exact hinv.room.count_app
        count_lam := by rw [hcl]; exact hinv.room.count_lam
        count_pi := by rw [hcp]; exact hinv.room.count_pi
        count_gen := by
          show g.count + 1 = genEnterCount x.st (h + sz)
          rw [hcg, hinv.room.count_gen]
        limit_app := hinv.room.limit_app
        limit_lam := hinv.room.limit_lam
        limit_pi := hinv.room.limit_pi
        limit_gen := hinv.room.limit_gen }
    have hve : x.st.node? h = some entv.node := by rw [hnodev]; exact hv
    have hvc : (cutTo x.st (h + sz)).node? h = some entv.node := by rw [hnodev]; exact hat
    obtain ⟨hfix, hkey, hbig, hnat⟩ := payload_at_cut2 hok.2.2 hve hvc hinv.arena
    have hrdiv : s.regs.rdi.toBitVec = BitVec.ofNat 64 h := by
      apply BitVec.eq_of_toNat_eq; rw [hrdi, BitVec.toNat_ofNat]; omega
    have hhash := hash32_lt v
    have hrdxv : s.regs.rdx.toBitVec = BitVec.ofNat 64 (hash32 v) := by
      apply BitVec.eq_of_toNat_eq; rw [hrdx, BitVec.toNat_ofNat]; omega
    xcut (Cut2.next img (g.put (g.way v d) (slotWord v h)) h sz)
    · refine ⟨⟨⟨hrsp, hsaved, hdf, hkept, haccF, hretok, hargsF⟩, hrdi, hr8, hr9, hle, htiles⟩,
        ?_, (by rw [← hszn]; exact hrestv), hsz1, hrsi, hlt⟩
      exact hinv.step_tabled hok.1.wf2 hok.1.arena hentv hszn rfl rfl rfl rfl
        (hinv.tables.tapp.grow hagree hnone
          (fun v' hv' => Or.inl (by rw [hsame v' hv']; exact hkav)))
        (hinv.tables.tlam.grow hagree hnone (fun v' hv' => Or.inl (by rw [hsame v' hv']; exact hklv)))
        (hinv.tables.tpi.grow hagree hnone (fun v' hv' => Or.inl (by rw [hsame v' hv']; exact hkpv)))
        hput ⟨rfl, rfl⟩ ⟨rfl, rfl⟩ ⟨rfl, rfl⟩ ⟨rfl, rfl⟩ hfix hkey hbig hnat ⟨rfl, rfl⟩ hroom
    · rw [hr11, hix, hrdiv, hrdxv, ConLecheX86.Prove.Store.GenFix.slot_or hh32, ← ofNat64_succ] at hm
      simp only [cutCells2, StoreCells2, GenCells]
      simp only [GenImg.put_n, ConLecheX86.Prove.Store.GenFix.gput_base, ConLecheX86.Prove.Store.GenFix.gput_lg,
        ConLecheX86.Prove.Store.GenFix.gput_count, ConLecheX86.Prove.Store.GenFix.gput_limit, gput_flg,
        ConLecheX86.Prove.Store.GenFix.gput_slots]
      xsep hm
    · exact next_lt_room (by have := units_ge_three v; omega) hspan
  ·
    have hnz : (g.slots.getD (s.regs.rax.toBitVec.toNat / 8) 0#64 == 0#64) = false := by with_reducible assumption
    obtain ⟨hd1, hall⟩ := hocc (by
      intro h0
      unfold GenImg.slot at h0
      rw [hix, h0] at hnz
      exact absurd hnz (by decide))
    have hc := hreg ()
    have h16' : (BitVec.setWidth 8 (BitVec.setWidth 32 s.regs.rcx.toBitVec - 1#32) &&& 7#8 == 0#8) = false := by with_reducible assumption
    rw [hc] at h16'
    have h16 : (d + 1) % 8 ≠ 0 := fun h => by rw [(left_low4 _).mpr h] at h16'; exact absurd h16' (by decide)
    xcut (Cut2.gprobe img g h sz (d + 1) v)
    · refine ⟨⟨⟨hrsp, hsaved, hdf, hkept, haccF, hretok, hargsF⟩, hrdi, hr8, hr9, hle, htiles⟩, hinv, ⟨hv, hnl⟩, hwords, hlt,
        { rax := hinv.tables.tgen.on_step hrax (Or.inl h16), r11 := hr11, rdx := hrdx, rsi := hrsi, rcx := (zext32_32 _).trans hc, inGen := hinGen, miss := hall }⟩
    · rw [hr11] at hm
      first
        | exact hm
        | (simp only [cutCells2, StoreCells2, GenCells] at hm ⊢
           first
             | exact hm
             | xsep hm)
        | (simp only [cutCells2, StoreCells2, GenCells]
           xsep hm)
    · exact room_lt (Nat.lt_of_lt_of_le (gprobe_on_room hd1) (Nat.sub_le _ _))

end ConLecheX86.F2.Flush.Rehash
