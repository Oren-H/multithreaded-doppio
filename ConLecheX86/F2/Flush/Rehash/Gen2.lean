import ConLecheX86.F2.Flush.Rehash.Const2
import ConLecheX86.FlushCone.Prove.Cap16.RehashGen
import ConLecheX86.FlushCone.Prove.Cap16.RehashGProbe

open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open ConLecheX86.Model ConLecheX86.Prove.Store
open ConLecheX86.Prove.Cap16

namespace ConLecheX86.F2.Flush.Rehash

/-- **The payload units of the node at `h`, on the cut image**:
from the entry's `PayloadOK2` through the arena cut's kept units (`w1`, `w3`, `chunk`, `big`, `hdr`). -/
theorem payload_at_cut2 {st : Store} {P sb : Nat} {h : Handle} {us0 us : List (BitVec 32)} {v : Node}
    (hpay : PayloadOK2 st us0) (hv : st.node? h = some v) (hvc : (cutTo st P).node? h = some v)
    (hA : ArenaCut2 (cutTo st P) P sb us0 us) :
    (genFixed v = true → u64At us (h + 2) = genW1 v ∧ (genKey3 v = true → u64At us (h + 6) = genW3 v)) ∧
    (genVar v = true → ChunkKeyAt2 us h v) ∧
    (∀ n, v = .e (.natLit n) → 2 ^ 64 ≤ n →
      u64At us (h + 2) = BitVec.ofNat 64 (h + 6) ∧ u64At us (h + 6) = 29#64) ∧
    NatBitOK (hdrAt us h) v := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro hf
    obtain ⟨h1, h3⟩ := hpay.fixW2 h v hv hf
    refine ⟨?_, fun hk => ?_⟩
    · rw [hA.w1 h v hvc (small_false_of_fixed hf)]; exact h1
    · rw [hA.w3 h v hvc hk]; exact h3 hk
  · intro hg j hj
    rw [hA.chunk h v hvc hg j hj]; exact hpay.key2 h v hv hg j hj
  · intro n hn hb
    rw [hn] at hv hvc
    obtain ⟨h1, h2⟩ := hpay.bigLink2 h n hv hb
    refine ⟨?_, ?_⟩
    · rw [hA.w1 h _ hvc rfl]; exact h1
    · rw [hA.big h n hvc hb]; exact h2
  · unfold hdrAt
    rw [hA.hdr h v hvc]
    exact hpay.natBit2 h v hv

variable [XHost]

set_option maxHeartbeats 4000000 in
/-- The hash becomes T_GEN's home slot. -/
theorem r_gen {k : Nat} (hk : XInfixAt code2 k) (x : Args2) (R : SepProp) (ra : Int64) (t : MachineData)
    (img : StoreImg2) (g : GenImg) (h sz : Nat) (v : Node) :
    (cuts2 x R ra t).Region (capRehashC2.Outcome 16 x R ra t) (.gen img g h sz v) := by
  xenter hk
  obtain ⟨hregs, hinv, hv, hunits, hlt, ⟨hrax, hrdx, hrsi, hinGen⟩⟩ := hpre
  obtain ⟨⟨hrsp, hsaved, hdf, hkept, hacc, hretok, hargs⟩, hrdi, hr8, hr9, hle, htiles⟩ := hregs
  have hargsF := hargs
  have haccF := hacc
  obtain ⟨⟨hwS, hwB, hwA, hwL, hwP⟩, hG⟩ := hacc
  have hlgp : 1 ≤ g.lg := hinv.tables.tgen.lg_pos
  have hlgl : g.lg ≤ 56 := hinv.tables.tgen.lg_le
  simp only [cutCells2, StoreCells2, GenCells]
  xrun hk
  xcut (Cut2.gprobe img g h sz 0 v)
  · refine ⟨⟨⟨hrsp, hsaved, hdf, hkept, haccF, hretok, hargsF⟩, hrdi, hr8, hr9, hle, htiles⟩, hinv,
      hv, hunits, hlt,
      { rax := ?_, r11 := ?_, rdx := hrdx, rsi := hrsi, lt := Nat.two_pow_pos _, inGen := hinGen,
        miss := fun e he => absurd he (Nat.not_lt_zero e) }⟩
    · rw [shamt8 hlgp hlgl, hrax, home8 _ _ hlgp hlgl, gwalk_zero _ _ hlgp hlgl]
    · rfl
  · simp only [cutCells2, StoreCells2, GenCells]
    xsep hm
  · exact room_lt (gen_room hlgl)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
/-- T_GEN's probe: an occupied slot sends the walk on, an empty one takes the node. -/
theorem r_gprobe {k : Nat} (hk : XInfixAt code2 k) (x : Args2) (R : SepProp) (ra : Int64) (t : MachineData)
    (img : StoreImg2) (g : GenImg) (h sz d : Nat) (v : Node) :
    (cuts2 x R ra t).Region (capRehashC2.Outcome 16 x R ra t) (.gprobe img g h sz d v) := by
  xenter hk
  obtain ⟨hregs, hinv, hv, hwords, hlt, ⟨hrax, hr11, hrdx, hrsi, hd, hinGen, hmiss⟩⟩ := hpre
  obtain ⟨⟨hrsp, hsaved, hdf, hkept, hacc, hretok, hargs⟩, hrdi, hr8, hr9, hle, htiles⟩ := hregs
  have hargsF := hargs
  have haccF := hacc
  obtain ⟨hok, hcut, htiled, hz, hpsb, hpt, hsb64, hP1, hlimA, hlimL, hlimP, hlimG⟩ := hargs
  obtain ⟨⟨hwS, hwB, hwA, hwL, hwP⟩, hG⟩ := hacc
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
  have hwl : g.walk (g.home v) d < g.n := GenImg.walk_lt _ _ _
  have hn56 : g.n ≤ 2 ^ 56 := by
    unfold GenImg.n
    exact Nat.pow_le_pow_right (by omega) hlgl
  have hix : s.regs.rax.toBitVec.toNat / 8 = g.walk (g.home v) d := by omega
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
  xrun hk
  ·
    have hnz : (g.slots.getD (s.regs.rax.toBitVec.toNat / 8) 0#64 == 0#64) = false := by assumption
    have hnz' : g.slot (g.walk (g.home v) d) ≠ 0#64 := by
      intro h0
      unfold GenImg.slot at h0
      rw [hix, h0] at hnz
      exact absurd hnz (by decide)
    have hd1 : d + 1 < g.n := by
      refine Nat.lt_of_not_le fun hc => ?_
      obtain ⟨de, hde, hzz⟩ := hinv.tables.tgen.exists_empty (g.home v)
      rcases Nat.lt_or_ge de d with h1 | h1
      · exact hmiss de h1 hzz
      · have hde' : de = d := by omega
        subst hde'
        exact hnz' hzz
    xcut (Cut2.gprobe img g h sz (d + 1) v)
    · refine ⟨⟨⟨hrsp, hsaved, hdf, hkept, haccF, hretok, hargsF⟩, hrdi, hr8, hr9, hle, htiles⟩, hinv,
        hv, hwords, hlt,
        { rax := ?_, r11 := hr11, rdx := hrdx, rsi := hrsi, lt := hd1, inGen := hinGen, miss := ?_ }⟩
      · show ((s.regs.rax.toBitVec + 8#64) &&& BitVec.ofNat 64 ((g.n - 1) * 8)).toNat =
          8 * g.walk (g.home v) (d + 1)
        rw [wrap8 g hrax hwl hlgl, GenImg.walk_succ]
      · intro e he
        rcases Nat.lt_or_ge e d with h1 | h1
        · exact hmiss e h1
        · have he' : e = d := by omega
          subst he'
          exact hnz'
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
    have hzz : g.slots.getD (s.regs.rax.toBitVec.toNat / 8) 0#64 = 0#64 := by assumption
    have hz0 : g.slot (g.walk (g.home v) d) = 0#64 := by
      show g.slots.getD _ 0#64 = 0#64
      rw [← hix, hzz]
    have hwfc : (cutTo x.st h).WF :=
      cutTo_wf2 hok.1.wf2 hinv.below (by omega) hh1
    have hszn : entv.node.units = sz := by rw [hnodev, hwords]
    have hsz1 : 1 ≤ sz := by
      have h2 := units_ge_three v
      omega
    obtain ⟨hkav, hklv, hkpv⟩ := keys_of_inGen hinGen
    have hcg : genCount x.st (h + sz) = genCount x.st h + 1 := by
      have hstep := nodeCount_step2 (p := inGen) hok.1.wf2 hentv hszn
      rw [genCount, genCount, hstep, hnodev, hinGen]
      rfl
    have hmono : genCount x.st (h + sz) ≤ genCount x.st x.P := nodeCount_mono hspan
    have hlimg : g.count < g.limit := by
      have hc := hinv.room.count_gen
      have hl := hinv.room.limit_gen
      omega
    have hca : kindCount x.st (h + sz) keyApp = kindCount x.st h keyApp := by
      have hstep := nodeCount_step2 (p := fun w => (keyApp w).isSome) hok.1.wf2 hentv hszn
      rw [kindCount, kindCount, hstep, hnodev, hkav]
      rfl
    have hcl : kindCount x.st (h + sz) keyLam = kindCount x.st h keyLam := by
      have hstep := nodeCount_step2 (p := fun w => (keyLam w).isSome) hok.1.wf2 hentv hszn
      rw [kindCount, kindCount, hstep, hnodev, hklv]
      rfl
    have hcp : kindCount x.st (h + sz) keyPi = kindCount x.st h keyPi := by
      have hstep := nodeCount_step2 (p := fun w => (keyPi w).isSome) hok.1.wf2 hentv hszn
      rw [kindCount, kindCount, hstep, hnodev, hkpv]
      rfl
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
    have hput : GenOK (cutTo x.st (h + sz)) (g.put (g.walk (g.home v) d) (slotWord v h)) := by
      refine GenOK.put_fix hinv.tables.tgen hwfc hinGen ?_ (by rw [cutTo_top]; omega) hd hz0
        (fun e he => hmiss e he) hlimg
      intro q
      rw [cutTo_top]
      by_cases hq : (q : Nat) = h
      · have hqh : q = h := hq
        rw [if_pos hq, hqh]
        exact hat
      · rw [if_neg hq]
        exact hagree q hq
    have hroom : RoomOK2 x.st (h + sz) x.img img x.g (g.put (g.walk (g.home v) d) (slotWord v h)) :=
      { count_app := by rw [hca]; exact hinv.room.count_app
        count_lam := by rw [hcl]; exact hinv.room.count_lam
        count_pi := by rw [hcp]; exact hinv.room.count_pi
        count_gen := by
          show g.count + 1 = genCount x.st (h + sz)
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
    xcut (Cut2.next img (g.put (g.walk (g.home v) d) (slotWord v h)) h sz)
    · refine ⟨⟨⟨hrsp, hsaved, hdf, hkept, haccF, hretok, hargsF⟩, hrdi, hr8, hr9, hle, htiles⟩,
        ?_, (by rw [← hszn]; exact hrestv), hsz1, hrsi, hlt⟩
      exact hinv.step_tabled hok.1.wf2 hok.1.arena hentv hszn rfl rfl rfl rfl
        (HotOK.grow hinv.tables.tapp hagree hnone (fun v' hv' => by rw [hsame v' hv']; exact ConLecheX86.Hand.Prove.Store.HomeRange.keyAppL_none hkav))
        (HotOK.grow hinv.tables.tlam hagree hnone (fun v' hv' => by rw [hsame v' hv']; exact hklv))
        (HotOK.grow hinv.tables.tpi hagree hnone (fun v' hv' => by rw [hsame v' hv']; exact hkpv))
        hput ⟨rfl, rfl⟩ ⟨rfl, rfl⟩ ⟨rfl, rfl⟩ ⟨rfl, rfl⟩ hfix hkey hbig hnat hroom
    · rw [hr11, hix, hrdiv, hrdxv, ConLecheX86.Prove.Store.GenFix.slot_or hh32, ← ofNat64_succ] at hm
      simp only [cutCells2, StoreCells2, GenCells]
      simp only [GenImg.put_n, ConLecheX86.Prove.Store.GenFix.gput_base, ConLecheX86.Prove.Store.GenFix.gput_lg,
        ConLecheX86.Prove.Store.GenFix.gput_count, ConLecheX86.Prove.Store.GenFix.gput_limit,
        ConLecheX86.Prove.Store.GenFix.gput_slots]
      xsep hm
    · exact next_lt_room (by have := units_ge_three v; omega) hspan

end ConLecheX86.F2.Flush.Rehash
