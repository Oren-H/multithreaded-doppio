import ConLecheX86.F2.Flush.Rehash.Put2
import ConLecheX86.FlushCone.Prove.Cap16.RehashProbe

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open ConLecheX86.Model ConLecheX86.Prove.Store
open ConLecheX86.Prove.Cap16
open ConLecheX86.Hand.Prove.Store.HotSeq

namespace ConLecheX86.F2.Flush.Rehash

theorem zext32_32 (v : BitVec 32) : BitVec.setWidth 32 (BitVec.setWidth 64 v) = v := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_setWidth]
  have := v.isLt
  omega

variable [XHost]

set_option maxHeartbeats 4000000 in
/-- T_APP's probe: an occupied slot sends the walk on, an empty one takes the node. -/
theorem r_aprobe {k : Nat} (hk : XInfixAt code2 k) (x : Args2) (R : SepProp) (ra : Int64) (t : MachineData)
    (img : StoreImg2) (g : GenImg) (h sz d : Nat) (v : Node) :
    (cuts2 x R ra t).Region (capRehashC2.Outcome 16 x R ra t) (.aprobe img g h sz d v) := by
  xenter hk
  obtain ⟨hregs, hinv, hv, hwords, hlt, ⟨hrax, hr11, hrsi, hrcx, hr10, hkey, hnb, hmiss⟩⟩ := hpre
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
  have hbase : img.tapp.base = x.img.tapp.base := hinv.tables.base_app.1
  have hlg : img.tapp.lg = x.img.tapp.lg := hinv.tables.base_app.2
  have hn : img.tapp.n = x.img.tapp.n := hot_n_eq hlg
  have hwT : WrOK s.regs.r11.toBitVec (4 * img.tapp.n) := by rw [hr11, hbase, hn]; exact hwA
  have hlgp : 1 ≤ img.tapp.lg := hinv.tables.tapp.lg_pos
  have hlgl : img.tapp.lg ≤ 56 := hinv.tables.tapp.lg_le
  have hslen : img.tapp.slots.length = img.tapp.n := hinv.tables.tapp.len
  have hwl : slotSeq img.tapp (hotKey2 img h) d < img.tapp.n := slotSeq_lt _ _ _
  have hn56 : img.tapp.n ≤ 2 ^ 56 := by
    unfold HotImg.n
    exact Nat.pow_le_pow_right (by omega) hlgl
  have hix : s.regs.rax.toBitVec.toNat / 4 = slotSeq img.tapp (hotKey2 img h) d := by omega
  have hcap : x.st.top ≤ x.st.cap := hok.1.wf2.top_le
  have hcap32 : x.st.cap ≤ 2 ^ 32 := hok.1.wf2.cap_le
  have htop : x.img.top = x.st.top := hok.1.top
  have hh32 : h < 2 ^ 32 := by omega
  have hh1 : 1 ≤ h := by
    have hs := (hok.1.wf2.span h entv hentv).1
    simp only [Handle] at hs
    omega
  simp only [cutCells2, StoreCells2, HotCellsLam2, HotCellsPi2, HotCellsApp2, HotCells]
  rw [← hr11]
  have hocc : img.tapp.slot (slotSeq img.tapp (hotKey2 img h) d) ≠ 0 → d + 1 < seqLen4 img.tapp ∧ ∀ e, e < d + 1 → img.tapp.slot (slotSeq img.tapp (hotKey2 img h) e) ≠ 0 := by
    intro hnz
    have hall : ∀ e, e < d + 1 → img.tapp.slot (slotSeq img.tapp (hotKey2 img h) e) ≠ 0 := by
      intro e he
      rcases Nat.lt_or_ge e d with h1 | h1
      · exact hmiss e h1
      · obtain rfl : e = d := by omega
        exact hnz
    exact ⟨hinv.tables.tapp.next_lt hall, hall⟩
  have hd32 := hinv.tables.tapp.seqLen_lt
  have hreg : Unit → BitVec.setWidth 32 s.regs.rcx.toBitVec - 1#32 = left4 (d + 1) ∧ s.regs.r10.toBitVec = runKey4 (hotKey2 img h) d :=
    fun _ => ⟨by rw [hrcx]; exact left4_succ d, hr10⟩
  clear hrcx hr10
  xrun hk
  ·
    have hzz : img.tapp.slots.getD (s.regs.rax.toBitVec.toNat / 4) 0#32 = 0#32 := by with_reducible assumption
    have hz0 : img.tapp.slot (slotSeq img.tapp (hotKey2 img h) d) = 0 := by
      show (img.tapp.slots.getD _ 0#32).toNat = 0
      rw [← hix, hzz]
      rfl
    have hwfc : (cutTo x.st h).WF :=
      cutTo_wf2 hok.1.wf2 hinv.below (by omega) hh1
    have hkeyv : keyApp v = some (hotKey2 img h) := hkey
    have hcount : enterCount x.st (h + sz) keyApp = enterCount x.st h keyApp + 1 :=
      enterCount_one hok.1.wf2 hentv (by rw [hnodev, hwords]) (by rw [hnodev]; exact hkeyv) (by rw [hnodev]; exact hnb)
    have hmono : enterCount x.st (h + sz) keyApp ≤ enterCount x.st x.P keyApp :=
      enterCount_mono hspan
    have hroomc : img.tapp.count < img.tapp.limit := by
      have hc := hinv.room.count_app
      have hl := hinv.room.limit_app
      omega
    obtain ⟨fh, ah, hvapp⟩ := app_of_keyApp hkey
    have hszn : entv.node.units = sz := by rw [hnodev, hwords]
    have hsz1 : 1 ≤ sz := by
      have h2 := Node.units_pos v
      omega
    have hklamv : keyLam v = none := by rw [hvapp]; rfl
    have hkpiv : keyPi v = none := by rw [hvapp]; rfl
    have hgenv : inGen v = false := by rw [hvapp]; rfl
    have hfixn : genFixed entv.node = false := by rw [hnodev, hvapp]; rfl
    have hvarn : genVar entv.node = false := by rw [hnodev, hvapp]; rfl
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
    have hput : HotOKs keyApp (ConLecheX86.Hand.Prove.Store.HotNear.BehindEx placeApp) (cutTo x.st (h + sz))
        (img.tapp.put (slotSeq img.tapp (hotKey2 img h) d) h) := by
      refine HotOKs.put hwfc hinv.tables.tapp hkeyv ?_ (by rw [cutTo_top]; omega) (slotSeq_lt _ _ _) hz0
        hroomc (Or.inr ⟨d, rfl, fun e he => hmiss e he⟩) (fun _ _ _ hx => hx)
      intro q
      rw [cutTo_top]
      by_cases hq : (q : Nat) = h
      · have hqh : q = h := hq
        rw [if_pos hq, hqh]
        exact hat
      · rw [if_neg hq]
        exact hagree q hq
    have hcl : enterCount x.st (h + sz) keyLam = enterCount x.st h keyLam :=
      enterCount_other hok.1.wf2 hentv hszn (by rw [hnodev]; exact hklamv)
    have hcp : enterCount x.st (h + sz) keyPi = enterCount x.st h keyPi :=
      enterCount_other hok.1.wf2 hentv hszn (by rw [hnodev]; exact hkpiv)
    have hcg : genEnterCount x.st (h + sz) = genEnterCount x.st h :=
      genEnterCount_other hok.1.wf2 hentv hszn (Or.inl (by rw [hnodev]; exact hgenv))
    have hroom : RoomOK2 x.st (h + sz) x.img
        { img with tapp := img.tapp.put (slotSeq img.tapp (hotKey2 img h) d) h } x.g g :=
      { count_app := by
          show img.tapp.count + 1 = enterCount x.st (h + sz) keyApp
          rw [hcount, hinv.room.count_app]
        count_lam := by rw [hcl]; exact hinv.room.count_lam
        count_pi := by rw [hcp]; exact hinv.room.count_pi
        count_gen := by rw [hcg]; exact hinv.room.count_gen
        limit_app := hinv.room.limit_app
        limit_lam := hinv.room.limit_lam
        limit_pi := hinv.room.limit_pi
        limit_gen := hinv.room.limit_gen }
    xcut (Cut2.next { img with tapp := img.tapp.put (slotSeq img.tapp (hotKey2 img h) d) h }
      g h sz)
    · refine ⟨⟨⟨hrsp, hsaved, hdf, hkept, haccF, hretok, hargsF⟩, hrdi, hr8, hr9, hle, htiles⟩,
        ?_, (by rw [← hszn]; exact hrestv), hsz1, hrsi, hlt⟩
      refine ScanInv2.step_tabled hinv hok.1.wf2 hok.1.arena hentv hszn rfl rfl rfl rfl hput
        (hinv.tables.tlam.grow hagree hnone (fun v' hv' => Or.inl (by rw [hsame v' hv']; exact hklamv)))
        (hinv.tables.tpi.grow hagree hnone (fun v' hv' => Or.inl (by rw [hsame v' hv']; exact hkpiv)))
        (GenOKx.grow hinv.tables.tgen hagree hnone (fun v' hv' => Or.inl (by rw [hsame v' hv']; exact hgenv)))
        ⟨rfl, rfl⟩ ⟨rfl, rfl⟩ ⟨rfl, rfl⟩ ⟨rfl, rfl⟩ ?_ ?_ ?_ ?_ ⟨rfl, rfl⟩ hroom
      · intro hx
        rw [hfixn] at hx
        exact Bool.noConfusion hx
      · intro hx
        rw [hvarn] at hx
        exact Bool.noConfusion hx
      · intro n hn
        rw [hnodev, hvapp] at hn
        simp at hn
      · show NatBitOK _ entv.node
        rw [hnodev, hvapp]
        trivial
    · rw [hr11, hix, setWidth32_toNat hrdi, ofNat64_room_pred _ _ hroomc] at hm
      simp only [cutCells2, StoreCells2, HotCellsLam2, HotCellsPi2, HotCellsApp2, HotCells]
      simp only [HotImg.put_n, hput_base, hput_lg, hput_count, hput_limit, hput_near, hput_slots]
      simp only [HotImg.n] at hm ⊢
      xsep hm
    · have h3 : v.units = 3 := by rw [hvapp]; rfl
      exact next_lt_room (by omega) hspan
  ·
    have hnz : (img.tapp.slots.getD (s.regs.rax.toBitVec.toNat / 4) 0#32 == 0#32) = false := by with_reducible assumption
    obtain ⟨hd1, hall⟩ := hocc (by
      have hne := slot_ne_zero_of_beq hnz
      rw [hix] at hne
      exact hne)
    obtain ⟨hc, hr10⟩ := hreg ()
    have h16' : BitVec.setWidth 8 (BitVec.setWidth 32 s.regs.rcx.toBitVec - 1#32) &&& 3#8 = 0#8 := by with_reducible assumption
    have ha : (256#32).ult (BitVec.setWidth 32 s.regs.rcx.toBitVec - 1#32) = false := by with_reducible assumption
    rw [hc] at h16' ha
    have h16 := (left4_low2 _).mp h16'
    have hn : d + 1 < 264 := by
      refine Nat.lt_of_not_le fun h => ?_
      have := (left4_above h16 (Nat.succ_pos d) (by omega)).mpr h
      simp only [BitVec.ult, BitVec.toNat_ofNat, decide_eq_false_iff_not] at ha
      omega
    have hj : (BitVec.setWidth 32 s.regs.rcx.toBitVec - 1#32).ult 248#32 = false := by with_reducible assumption
    rw [hc] at hj
    have h12 : d + 1 ≤ 12 := by
      refine Nat.le_of_not_lt fun h => ?_
      have := (left4_near hn h16).mpr h
      simp only [BitVec.ult, BitVec.toNat_ofNat, decide_eq_false_iff_not] at hj
      omega
    have hr : s.regs.r10.toBitVec * 11400714819323198485#64 = runKey4 (hotKey2 img h) (d + 1) := by
      rw [hr10, BitVec.mul_comm]; exact runKey4_far _ h16 hn
    have hb := hinv.tables.tapp.bytes_step (hinv.tables.tapp.near_step hr h16 h12)
    obtain ⟨q, hq⟩ : ∃ q, s.regs.r10.toBitVec * 11400714819323198485#64 = q := ⟨_, rfl⟩
    rw [hq] at hr hb ⊢
    obtain ⟨w, hw⟩ : ∃ w, BitVec.ofInt 64 ((BitVec.unsigned q * (BitVec.ofNat 64 img.tapp.near).unsigned) >>> 64) = w := ⟨_, rfl⟩
    rw [hw] at hb ⊢
    clear hq hw
    xcut (Cut2.aprobe img g h sz (d + 1) v)
    · refine ⟨⟨⟨hrsp, hsaved, hdf, hkept, haccF, hretok, hargsF⟩, hrdi, hr8, hr9, hle, htiles⟩, hinv,
        hv, hwords, hlt, { rax := hb, r11 := hr11, rsi := hrsi, rcx := (zext32_32 _).trans hc, r10 := hr, key := hkey, apart := hnb, miss := hall }⟩
    · rw [hr11] at hm
      first
        | exact hm
        | (simp only [cutCells2, StoreCells2, HotCellsLam2, HotCellsPi2, HotCellsApp2, HotCells] at hm ⊢
           first
             | exact hm
             | xsep hm)
        | (simp only [cutCells2, StoreCells2, HotCellsLam2, HotCellsPi2, HotCellsApp2, HotCells]
           xsep hm)
    · exact room_lt (by omega)
  ·
    have hnz : (img.tapp.slots.getD (s.regs.rax.toBitVec.toNat / 4) 0#32 == 0#32) = false := by with_reducible assumption
    obtain ⟨hd1, hall⟩ := hocc (by
      have hne := slot_ne_zero_of_beq hnz
      rw [hix] at hne
      exact hne)
    obtain ⟨hc, hr10⟩ := hreg ()
    have h16' : BitVec.setWidth 8 (BitVec.setWidth 32 s.regs.rcx.toBitVec - 1#32) &&& 3#8 = 0#8 := by with_reducible assumption
    have ha : (256#32).ult (BitVec.setWidth 32 s.regs.rcx.toBitVec - 1#32) = true := by with_reducible assumption
    rw [hc] at h16' ha
    have h16 := (left4_low2 _).mp h16'
    have hn : 264 ≤ d + 1 := by
      refine (left4_above h16 (Nat.succ_pos d) (by omega)).mp ?_
      simp only [BitVec.ult, BitVec.toNat_ofNat, decide_eq_true_eq] at ha
      omega
    xcut (Cut2.aprobe img g h sz (d + 1) v)
    · refine ⟨⟨⟨hrsp, hsaved, hdf, hkept, haccF, hretok, hargsF⟩, hrdi, hr8, hr9, hle, htiles⟩, hinv,
        hv, hwords, hlt, { rax := hinv.tables.tapp.on_step4 hrax (Or.inr hn), r11 := hr11, rsi := hrsi, rcx := (zext32_32 _).trans hc, r10 := hr10.trans (runKey4_on _ (Or.inr hn)).symm, key := hkey, apart := hnb, miss := hall }⟩
    · rw [hr11] at hm
      first
        | exact hm
        | (simp only [cutCells2, StoreCells2, HotCellsLam2, HotCellsPi2, HotCellsApp2, HotCells] at hm ⊢
           first
             | exact hm
             | xsep hm)
        | (simp only [cutCells2, StoreCells2, HotCellsLam2, HotCellsPi2, HotCellsApp2, HotCells]
           xsep hm)
    · exact room_lt (by omega)
  ·
    have hnz : (img.tapp.slots.getD (s.regs.rax.toBitVec.toNat / 4) 0#32 == 0#32) = false := by with_reducible assumption
    obtain ⟨hd1, hall⟩ := hocc (by
      have hne := slot_ne_zero_of_beq hnz
      rw [hix] at hne
      exact hne)
    obtain ⟨hc, hr10⟩ := hreg ()
    have h16' : BitVec.setWidth 8 (BitVec.setWidth 32 s.regs.rcx.toBitVec - 1#32) &&& 3#8 = 0#8 := by with_reducible assumption
    have ha : (256#32).ult (BitVec.setWidth 32 s.regs.rcx.toBitVec - 1#32) = false := by with_reducible assumption
    rw [hc] at h16' ha
    have h16 := (left4_low2 _).mp h16'
    have hn : d + 1 < 264 := by
      refine Nat.lt_of_not_le fun h => ?_
      have := (left4_above h16 (Nat.succ_pos d) (by omega)).mpr h
      simp only [BitVec.ult, BitVec.toNat_ofNat, decide_eq_false_iff_not] at ha
      omega
    have hj : (BitVec.setWidth 32 s.regs.rcx.toBitVec - 1#32).ult 248#32 = true := by with_reducible assumption
    rw [hc] at hj
    have h12 : 12 < d + 1 := by
      refine (left4_near hn h16).mp ?_
      simp only [BitVec.ult, BitVec.toNat_ofNat, decide_eq_true_eq] at hj
      omega
    have hr : s.regs.r10.toBitVec * 11400714819323198485#64 = runKey4 (hotKey2 img h) (d + 1) := by
      rw [hr10, BitVec.mul_comm]; exact runKey4_far _ h16 hn
    have hb := hinv.tables.tapp.bytes_step (hinv.tables.tapp.far_step hr h16 h12 hn)
    obtain ⟨q, hq⟩ : ∃ q, s.regs.r10.toBitVec * 11400714819323198485#64 = q := ⟨_, rfl⟩
    rw [hq] at hr hb ⊢
    obtain ⟨w, hw⟩ : ∃ w, BitVec.ofInt 64 ((BitVec.unsigned q * (BitVec.ofNat 64 img.tapp.limit).unsigned) >>> 64) = w := ⟨_, rfl⟩
    rw [hw] at hb ⊢
    clear hq hw
    xcut (Cut2.aprobe img g h sz (d + 1) v)
    · refine ⟨⟨⟨hrsp, hsaved, hdf, hkept, haccF, hretok, hargsF⟩, hrdi, hr8, hr9, hle, htiles⟩, hinv,
        hv, hwords, hlt, { rax := hb, r11 := hr11, rsi := hrsi, rcx := (zext32_32 _).trans hc, r10 := hr, key := hkey, apart := hnb, miss := hall }⟩
    · rw [hr11] at hm
      first
        | exact hm
        | (simp only [cutCells2, StoreCells2, HotCellsLam2, HotCellsPi2, HotCellsApp2, HotCells] at hm ⊢
           first
             | exact hm
             | xsep hm)
        | (simp only [cutCells2, StoreCells2, HotCellsLam2, HotCellsPi2, HotCellsApp2, HotCells]
           xsep hm)
    · exact room_lt (by omega)
  ·
    have hnz : (img.tapp.slots.getD (s.regs.rax.toBitVec.toNat / 4) 0#32 == 0#32) = false := by with_reducible assumption
    obtain ⟨hd1, hall⟩ := hocc (by
      have hne := slot_ne_zero_of_beq hnz
      rw [hix] at hne
      exact hne)
    obtain ⟨hc, hr10⟩ := hreg ()
    have h16' : (BitVec.setWidth 8 (BitVec.setWidth 32 s.regs.rcx.toBitVec - 1#32) &&& 3#8 == 0#8) = false := by with_reducible assumption
    rw [hc] at h16'
    have h16 : (d + 1) % 4 ≠ 0 := fun h => by rw [(left4_low2 _).mpr h] at h16'; exact absurd h16' (by decide)
    xcut (Cut2.aprobe img g h sz (d + 1) v)
    · refine ⟨⟨⟨hrsp, hsaved, hdf, hkept, haccF, hretok, hargsF⟩, hrdi, hr8, hr9, hle, htiles⟩, hinv,
        hv, hwords, hlt, { rax := hinv.tables.tapp.on_step4 hrax (Or.inl h16), r11 := hr11, rsi := hrsi, rcx := (zext32_32 _).trans hc, r10 := hr10.trans (runKey4_on _ (Or.inl h16)).symm, key := hkey, apart := hnb, miss := hall }⟩
    · rw [hr11] at hm
      first
        | exact hm
        | (simp only [cutCells2, StoreCells2, HotCellsLam2, HotCellsPi2, HotCellsApp2, HotCells] at hm ⊢
           first
             | exact hm
             | xsep hm)
        | (simp only [cutCells2, StoreCells2, HotCellsLam2, HotCellsPi2, HotCellsApp2, HotCells]
           xsep hm)
    · exact room_lt (by omega)

end ConLecheX86.F2.Flush.Rehash
