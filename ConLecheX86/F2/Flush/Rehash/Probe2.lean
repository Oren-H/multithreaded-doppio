import ConLecheX86.F2.Flush.Rehash.Put2
import ConLecheX86.FlushCone.Prove.Cap16.RehashProbe

open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open ConLecheX86.Model ConLecheX86.Prove.Store
open ConLecheX86.Prove.Cap16
open ConLecheX86.Hand.Prove.Store.HomeRange

namespace ConLecheX86.F2.Flush.Rehash

variable [XHost]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
/-- T_APP's probe: an occupied slot sends the walk on, an empty one takes the node. -/
theorem r_aprobe {k : Nat} (hk : XInfixAt code2 k) (x : Args2) (R : SepProp) (ra : Int64) (t : MachineData)
    (img : StoreImg2) (g : GenImg) (h sz d : Nat) (v : Node) :
    (cuts2 x R ra t).Region (capRehashC2.Outcome 16 x R ra t) (.aprobe img g h sz d v) := by
  xenter hk
  obtain ⟨hregs, hinv, hv, hwords, hlt, ⟨hrax, hr11, hrsi, hd, hkey, hmiss⟩⟩ := hpre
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
  have hbase : img.tapp.base = x.img.tapp.base := hinv.tables.base_app.1
  have hlg : img.tapp.lg = x.img.tapp.lg := hinv.tables.base_app.2
  have hn : img.tapp.n = x.img.tapp.n := hot_n_eq hlg
  have hwT : WrOK s.regs.r11.toBitVec (4 * img.tapp.n) := by rw [hr11, hbase, hn]; exact hwA
  have hlgp : 1 ≤ img.tapp.lg := hinv.tables.tapp.lg_pos
  have hlgl : img.tapp.lg ≤ 56 := hinv.tables.tapp.lg_le
  have hslen : img.tapp.slots.length = img.tapp.n := hinv.tables.tapp.len
  have hwl : img.tapp.walk (img.tapp.home (rangeKey img.tapp (hotKey2 img h))) d < img.tapp.n := HotImg.walk_lt _ _ _
  have hn56 : img.tapp.n ≤ 2 ^ 56 := by
    unfold HotImg.n
    exact Nat.pow_le_pow_right (by omega) hlgl
  have hix : s.regs.rax.toBitVec.toNat / 4 = img.tapp.walk (img.tapp.home (rangeKey img.tapp (hotKey2 img h))) d := by omega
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
  xrun hk
  ·
    have hnz : (img.tapp.slots.getD (s.regs.rax.toBitVec.toNat / 4) 0#32 == 0#32) = false := by assumption
    have hnz' : img.tapp.slot (img.tapp.walk (img.tapp.home (rangeKey img.tapp (hotKey2 img h))) d) ≠ 0 := by
      have hne := slot_ne_zero_of_beq hnz
      rw [hix] at hne
      exact hne
    have hd1 : d + 1 < img.tapp.n := by
      refine Nat.lt_of_not_le fun hc => ?_
      obtain ⟨de, hde, hzz⟩ := hinv.tables.tapp.exists_empty (img.tapp.home (rangeKey img.tapp (hotKey2 img h)))
      rcases Nat.lt_or_ge de d with h1 | h1
      · exact hmiss de h1 hzz
      · have hde' : de = d := by omega
        subst hde'
        exact hnz' hzz
    xcut (Cut2.aprobe img g h sz (d + 1) v)
    · refine ⟨⟨⟨hrsp, hsaved, hdf, hkept, haccF, hretok, hargsF⟩, hrdi, hr8, hr9, hle, htiles⟩, hinv,
        hv, hwords, hlt, { rax := ?_, r11 := hr11, rsi := hrsi, lt := hd1, key := hkey, miss := ?_ }⟩
      · show ((s.regs.rax.toBitVec + 4#64) &&& BitVec.ofNat 64 ((img.tapp.n - 1) * 4)).toNat =
          4 * img.tapp.walk (img.tapp.home (rangeKey img.tapp (hotKey2 img h))) (d + 1)
        rw [wrap_toNat img.tapp hrax hwl hlgl, HotImg.walk_succ]
      · intro e he
        rcases Nat.lt_or_ge e d with h1 | h1
        · exact hmiss e h1
        · have he' : e = d := by omega
          subst he'
          exact hnz'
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
    have hzz : img.tapp.slots.getD (s.regs.rax.toBitVec.toNat / 4) 0#32 = 0#32 := by assumption
    have hz0 : img.tapp.slot (img.tapp.walk (img.tapp.home (rangeKey img.tapp (hotKey2 img h))) d) = 0 := by
      show (img.tapp.slots.getD _ 0#32).toNat = 0
      rw [← hix, hzz]
      rfl
    have hwfc : (cutTo x.st h).WF :=
      cutTo_wf2 hok.1.wf2 hinv.below (by omega) hh1
    have hkeyv : keyApp v = some (hotKey2 img h) := hkey
    have hcount : kindCount x.st (h + sz) keyApp = kindCount x.st h keyApp + 1 := by
      have hstep := nodeCount_step2 (p := fun w => (keyApp w).isSome) hok.1.wf2 hentv (by rw [hnodev, hwords])
      rw [kindCount, kindCount, hstep, hnodev, hkeyv]
      rfl
    have hmono : kindCount x.st (h + sz) keyApp ≤ kindCount x.st x.P keyApp :=
      nodeCount_mono hspan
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
    have hput : HotOK (keyAppL img.tapp) (cutTo x.st (h + sz))
        (img.tapp.put (img.tapp.walk (img.tapp.home (rangeKey img.tapp (hotKey2 img h))) d) h) := by
      refine HotOK.put_at hinv.tables.tapp hwfc (keyAppL_eq hkeyv) ?_ (by rw [cutTo_top]; omega) hd hz0
        (fun e he => hmiss e he) hroomc
      intro q
      rw [cutTo_top]
      by_cases hq : (q : Nat) = h
      · have hqh : q = h := hq
        rw [if_pos hq, hqh]
        exact hat
      · rw [if_neg hq]
        exact hagree q hq
    have hcl : kindCount x.st (h + sz) keyLam = kindCount x.st h keyLam := by
      have hstep := nodeCount_step2 (p := fun w => (keyLam w).isSome) hok.1.wf2 hentv hszn
      rw [kindCount, kindCount, hstep, hnodev, hklamv]
      rfl
    have hcp : kindCount x.st (h + sz) keyPi = kindCount x.st h keyPi := by
      have hstep := nodeCount_step2 (p := fun w => (keyPi w).isSome) hok.1.wf2 hentv hszn
      rw [kindCount, kindCount, hstep, hnodev, hkpiv]
      rfl
    have hcg : genCount x.st (h + sz) = genCount x.st h := by
      have hstep := nodeCount_step2 (p := inGen) hok.1.wf2 hentv hszn
      rw [genCount, genCount, hstep, hnodev, hgenv]
      rfl
    have hroom : RoomOK2 x.st (h + sz) x.img
        { img with tapp := img.tapp.put (img.tapp.walk (img.tapp.home (rangeKey img.tapp (hotKey2 img h))) d) h } x.g g :=
      { count_app := by
          show img.tapp.count + 1 = kindCount x.st (h + sz) keyApp
          rw [hcount, hinv.room.count_app]
        count_lam := by rw [hcl]; exact hinv.room.count_lam
        count_pi := by rw [hcp]; exact hinv.room.count_pi
        count_gen := by rw [hcg]; exact hinv.room.count_gen
        limit_app := hinv.room.limit_app
        limit_lam := hinv.room.limit_lam
        limit_pi := hinv.room.limit_pi
        limit_gen := hinv.room.limit_gen }
    xcut (Cut2.next { img with tapp := img.tapp.put (img.tapp.walk (img.tapp.home (rangeKey img.tapp (hotKey2 img h))) d) h }
      g h sz)
    · refine ⟨⟨⟨hrsp, hsaved, hdf, hkept, haccF, hretok, hargsF⟩, hrdi, hr8, hr9, hle, htiles⟩,
        ?_, (by rw [← hszn]; exact hrestv), hsz1, hrsi, hlt⟩
      refine ScanInv2.step_tabled hinv hok.1.wf2 hok.1.arena hentv hszn rfl rfl rfl rfl hput
        (HotOK.grow hinv.tables.tlam hagree hnone (fun v' hv' => by rw [hsame v' hv']; exact hklamv))
        (HotOK.grow hinv.tables.tpi hagree hnone (fun v' hv' => by rw [hsame v' hv']; exact hkpiv))
        (GenOK.grow hinv.tables.tgen hagree hnone (fun v' hv' => by rw [hsame v' hv']; exact hgenv))
        ⟨rfl, rfl⟩ ⟨rfl, rfl⟩ ⟨rfl, rfl⟩ ⟨rfl, rfl⟩ ?_ ?_ ?_ ?_ hroom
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
      simp only [HotImg.put_n, hput_base, hput_lg, hput_count, hput_limit, hput_slots]
      simp only [HotImg.n] at hm ⊢
      xsep hm
    · have h3 : v.units = 3 := by rw [hvapp]; rfl
      exact next_lt_room (by omega) hspan

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
/-- T_LAM's probe: an occupied slot sends the walk on, an empty one takes the node. -/
theorem r_lprobe {k : Nat} (hk : XInfixAt code2 k) (x : Args2) (R : SepProp) (ra : Int64) (t : MachineData)
    (img : StoreImg2) (g : GenImg) (h sz d : Nat) (v : Node) :
    (cuts2 x R ra t).Region (capRehashC2.Outcome 16 x R ra t) (.lprobe img g h sz d v) := by
  xenter hk
  obtain ⟨hregs, hinv, hv, hwords, hlt, ⟨hrax, hr11, hrsi, hd, hkey, hmiss⟩⟩ := hpre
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
  have hbase : img.tlam.base = x.img.tlam.base := hinv.tables.base_lam.1
  have hlg : img.tlam.lg = x.img.tlam.lg := hinv.tables.base_lam.2
  have hn : img.tlam.n = x.img.tlam.n := hot_n_eq hlg
  have hwT : WrOK s.regs.r11.toBitVec (4 * img.tlam.n) := by rw [hr11, hbase, hn]; exact hwL
  have hlgp : 1 ≤ img.tlam.lg := hinv.tables.tlam.lg_pos
  have hlgl : img.tlam.lg ≤ 56 := hinv.tables.tlam.lg_le
  have hslen : img.tlam.slots.length = img.tlam.n := hinv.tables.tlam.len
  have hwl : img.tlam.walk (img.tlam.home (hotKey2 img h)) d < img.tlam.n := HotImg.walk_lt _ _ _
  have hn56 : img.tlam.n ≤ 2 ^ 56 := by
    unfold HotImg.n
    exact Nat.pow_le_pow_right (by omega) hlgl
  have hix : s.regs.rax.toBitVec.toNat / 4 = img.tlam.walk (img.tlam.home (hotKey2 img h)) d := by omega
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
  xrun hk
  ·
    have hnz : (img.tlam.slots.getD (s.regs.rax.toBitVec.toNat / 4) 0#32 == 0#32) = false := by assumption
    have hnz' : img.tlam.slot (img.tlam.walk (img.tlam.home (hotKey2 img h)) d) ≠ 0 := by
      have hne := slot_ne_zero_of_beq hnz
      rw [hix] at hne
      exact hne
    have hd1 : d + 1 < img.tlam.n := by
      refine Nat.lt_of_not_le fun hc => ?_
      obtain ⟨de, hde, hzz⟩ := hinv.tables.tlam.exists_empty (img.tlam.home (hotKey2 img h))
      rcases Nat.lt_or_ge de d with h1 | h1
      · exact hmiss de h1 hzz
      · have hde' : de = d := by omega
        subst hde'
        exact hnz' hzz
    xcut (Cut2.lprobe img g h sz (d + 1) v)
    · refine ⟨⟨⟨hrsp, hsaved, hdf, hkept, haccF, hretok, hargsF⟩, hrdi, hr8, hr9, hle, htiles⟩, hinv,
        hv, hwords, hlt, { rax := ?_, r11 := hr11, rsi := hrsi, lt := hd1, key := hkey, miss := ?_ }⟩
      · show ((s.regs.rax.toBitVec + 4#64) &&& BitVec.ofNat 64 ((img.tlam.n - 1) * 4)).toNat =
          4 * img.tlam.walk (img.tlam.home (hotKey2 img h)) (d + 1)
        rw [wrap_toNat img.tlam hrax hwl hlgl, HotImg.walk_succ]
      · intro e he
        rcases Nat.lt_or_ge e d with h1 | h1
        · exact hmiss e h1
        · have he' : e = d := by omega
          subst he'
          exact hnz'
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
    have hzz : img.tlam.slots.getD (s.regs.rax.toBitVec.toNat / 4) 0#32 = 0#32 := by assumption
    have hz0 : img.tlam.slot (img.tlam.walk (img.tlam.home (hotKey2 img h)) d) = 0 := by
      show (img.tlam.slots.getD _ 0#32).toNat = 0
      rw [← hix, hzz]
      rfl
    have hwfc : (cutTo x.st h).WF :=
      cutTo_wf2 hok.1.wf2 hinv.below (by omega) hh1
    have hkeyv : keyLam v = some (hotKey2 img h) := hkey
    have hcount : kindCount x.st (h + sz) keyLam = kindCount x.st h keyLam + 1 := by
      have hstep := nodeCount_step2 (p := fun w => (keyLam w).isSome) hok.1.wf2 hentv (by rw [hnodev, hwords])
      rw [kindCount, kindCount, hstep, hnodev, hkeyv]
      rfl
    have hmono : kindCount x.st (h + sz) keyLam ≤ kindCount x.st x.P keyLam :=
      nodeCount_mono hspan
    have hroomc : img.tlam.count < img.tlam.limit := by
      have hc := hinv.room.count_lam
      have hl := hinv.room.limit_lam
      omega
    obtain ⟨fh, ah, hvlam⟩ := lam_of_keyLam hkey
    have hszn : entv.node.units = sz := by rw [hnodev, hwords]
    have hsz1 : 1 ≤ sz := by
      have h2 := Node.units_pos v
      omega
    have hkappv : keyApp v = none := by rw [hvlam]; rfl
    have hkpiv : keyPi v = none := by rw [hvlam]; rfl
    have hgenv : inGen v = false := by rw [hvlam]; rfl
    have hfixn : genFixed entv.node = false := by rw [hnodev, hvlam]; rfl
    have hvarn : genVar entv.node = false := by rw [hnodev, hvlam]; rfl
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
    have hput : HotOK keyLam (cutTo x.st (h + sz))
        (img.tlam.put (img.tlam.walk (img.tlam.home (hotKey2 img h)) d) h) := by
      refine HotOK.put_at hinv.tables.tlam hwfc hkeyv ?_ (by rw [cutTo_top]; omega) hd hz0
        (fun e he => hmiss e he) hroomc
      intro q
      rw [cutTo_top]
      by_cases hq : (q : Nat) = h
      · have hqh : q = h := hq
        rw [if_pos hq, hqh]
        exact hat
      · rw [if_neg hq]
        exact hagree q hq
    have hcl : kindCount x.st (h + sz) keyApp = kindCount x.st h keyApp := by
      have hstep := nodeCount_step2 (p := fun w => (keyApp w).isSome) hok.1.wf2 hentv hszn
      rw [kindCount, kindCount, hstep, hnodev, hkappv]
      rfl
    have hcp : kindCount x.st (h + sz) keyPi = kindCount x.st h keyPi := by
      have hstep := nodeCount_step2 (p := fun w => (keyPi w).isSome) hok.1.wf2 hentv hszn
      rw [kindCount, kindCount, hstep, hnodev, hkpiv]
      rfl
    have hcg : genCount x.st (h + sz) = genCount x.st h := by
      have hstep := nodeCount_step2 (p := inGen) hok.1.wf2 hentv hszn
      rw [genCount, genCount, hstep, hnodev, hgenv]
      rfl
    have hroom : RoomOK2 x.st (h + sz) x.img
        { img with tlam := img.tlam.put (img.tlam.walk (img.tlam.home (hotKey2 img h)) d) h } x.g g :=
      { count_lam := by
          show img.tlam.count + 1 = kindCount x.st (h + sz) keyLam
          rw [hcount, hinv.room.count_lam]
        count_app := by rw [hcl]; exact hinv.room.count_app
        count_pi := by rw [hcp]; exact hinv.room.count_pi
        count_gen := by rw [hcg]; exact hinv.room.count_gen
        limit_lam := hinv.room.limit_lam
        limit_app := hinv.room.limit_app
        limit_pi := hinv.room.limit_pi
        limit_gen := hinv.room.limit_gen }
    xcut (Cut2.next { img with tlam := img.tlam.put (img.tlam.walk (img.tlam.home (hotKey2 img h)) d) h }
      g h sz)
    · refine ⟨⟨⟨hrsp, hsaved, hdf, hkept, haccF, hretok, hargsF⟩, hrdi, hr8, hr9, hle, htiles⟩,
        ?_, (by rw [← hszn]; exact hrestv), hsz1, hrsi, hlt⟩
      refine ScanInv2.step_tabled hinv hok.1.wf2 hok.1.arena hentv hszn rfl rfl rfl rfl
        (HotOK.grow hinv.tables.tapp hagree hnone (fun v' hv' => by rw [hsame v' hv']; exact keyAppL_none hkappv))
        hput
        (HotOK.grow hinv.tables.tpi hagree hnone (fun v' hv' => by rw [hsame v' hv']; exact hkpiv))
        (GenOK.grow hinv.tables.tgen hagree hnone (fun v' hv' => by rw [hsame v' hv']; exact hgenv))
        ⟨rfl, rfl⟩ ⟨rfl, rfl⟩ ⟨rfl, rfl⟩ ⟨rfl, rfl⟩ ?_ ?_ ?_ ?_ hroom
      · intro hx
        rw [hfixn] at hx
        exact Bool.noConfusion hx
      · intro hx
        rw [hvarn] at hx
        exact Bool.noConfusion hx
      · intro n hn
        rw [hnodev, hvlam] at hn
        simp at hn
      · show NatBitOK _ entv.node
        rw [hnodev, hvlam]
        trivial
    · rw [hr11, hix, setWidth32_toNat hrdi, ofNat64_room_pred _ _ hroomc] at hm
      simp only [cutCells2, StoreCells2, HotCellsLam2, HotCellsPi2, HotCellsApp2, HotCells]
      simp only [HotImg.put_n, hput_base, hput_lg, hput_count, hput_limit, hput_slots]
      simp only [HotImg.n] at hm ⊢
      xsep hm
    · have h3 : v.units = 3 := by rw [hvlam]; rfl
      exact next_lt_room (by omega) hspan

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
/-- T_PI's probe: an occupied slot sends the walk on, an empty one takes the node. -/
theorem r_pprobe {k : Nat} (hk : XInfixAt code2 k) (x : Args2) (R : SepProp) (ra : Int64) (t : MachineData)
    (img : StoreImg2) (g : GenImg) (h sz d : Nat) (v : Node) :
    (cuts2 x R ra t).Region (capRehashC2.Outcome 16 x R ra t) (.pprobe img g h sz d v) := by
  xenter hk
  obtain ⟨hregs, hinv, hv, hwords, hlt, ⟨hrax, hr11, hrsi, hd, hkey, hmiss⟩⟩ := hpre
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
  have hbase : img.tpi.base = x.img.tpi.base := hinv.tables.base_pi.1
  have hlg : img.tpi.lg = x.img.tpi.lg := hinv.tables.base_pi.2
  have hn : img.tpi.n = x.img.tpi.n := hot_n_eq hlg
  have hwT : WrOK s.regs.r11.toBitVec (4 * img.tpi.n) := by rw [hr11, hbase, hn]; exact hwP
  have hlgp : 1 ≤ img.tpi.lg := hinv.tables.tpi.lg_pos
  have hlgl : img.tpi.lg ≤ 56 := hinv.tables.tpi.lg_le
  have hslen : img.tpi.slots.length = img.tpi.n := hinv.tables.tpi.len
  have hwl : img.tpi.walk (img.tpi.home (hotKey2 img h)) d < img.tpi.n := HotImg.walk_lt _ _ _
  have hn56 : img.tpi.n ≤ 2 ^ 56 := by
    unfold HotImg.n
    exact Nat.pow_le_pow_right (by omega) hlgl
  have hix : s.regs.rax.toBitVec.toNat / 4 = img.tpi.walk (img.tpi.home (hotKey2 img h)) d := by omega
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
  xrun hk
  ·
    have hnz : (img.tpi.slots.getD (s.regs.rax.toBitVec.toNat / 4) 0#32 == 0#32) = false := by assumption
    have hnz' : img.tpi.slot (img.tpi.walk (img.tpi.home (hotKey2 img h)) d) ≠ 0 := by
      have hne := slot_ne_zero_of_beq hnz
      rw [hix] at hne
      exact hne
    have hd1 : d + 1 < img.tpi.n := by
      refine Nat.lt_of_not_le fun hc => ?_
      obtain ⟨de, hde, hzz⟩ := hinv.tables.tpi.exists_empty (img.tpi.home (hotKey2 img h))
      rcases Nat.lt_or_ge de d with h1 | h1
      · exact hmiss de h1 hzz
      · have hde' : de = d := by omega
        subst hde'
        exact hnz' hzz
    xcut (Cut2.pprobe img g h sz (d + 1) v)
    · refine ⟨⟨⟨hrsp, hsaved, hdf, hkept, haccF, hretok, hargsF⟩, hrdi, hr8, hr9, hle, htiles⟩, hinv,
        hv, hwords, hlt, { rax := ?_, r11 := hr11, rsi := hrsi, lt := hd1, key := hkey, miss := ?_ }⟩
      · show ((s.regs.rax.toBitVec + 4#64) &&& BitVec.ofNat 64 ((img.tpi.n - 1) * 4)).toNat =
          4 * img.tpi.walk (img.tpi.home (hotKey2 img h)) (d + 1)
        rw [wrap_toNat img.tpi hrax hwl hlgl, HotImg.walk_succ]
      · intro e he
        rcases Nat.lt_or_ge e d with h1 | h1
        · exact hmiss e h1
        · have he' : e = d := by omega
          subst he'
          exact hnz'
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
    have hzz : img.tpi.slots.getD (s.regs.rax.toBitVec.toNat / 4) 0#32 = 0#32 := by assumption
    have hz0 : img.tpi.slot (img.tpi.walk (img.tpi.home (hotKey2 img h)) d) = 0 := by
      show (img.tpi.slots.getD _ 0#32).toNat = 0
      rw [← hix, hzz]
      rfl
    have hwfc : (cutTo x.st h).WF :=
      cutTo_wf2 hok.1.wf2 hinv.below (by omega) hh1
    have hkeyv : keyPi v = some (hotKey2 img h) := hkey
    have hcount : kindCount x.st (h + sz) keyPi = kindCount x.st h keyPi + 1 := by
      have hstep := nodeCount_step2 (p := fun w => (keyPi w).isSome) hok.1.wf2 hentv (by rw [hnodev, hwords])
      rw [kindCount, kindCount, hstep, hnodev, hkeyv]
      rfl
    have hmono : kindCount x.st (h + sz) keyPi ≤ kindCount x.st x.P keyPi :=
      nodeCount_mono hspan
    have hroomc : img.tpi.count < img.tpi.limit := by
      have hc := hinv.room.count_pi
      have hl := hinv.room.limit_pi
      omega
    obtain ⟨fh, ah, hvpi⟩ := pi_of_keyPi hkey
    have hszn : entv.node.units = sz := by rw [hnodev, hwords]
    have hsz1 : 1 ≤ sz := by
      have h2 := Node.units_pos v
      omega
    have hklamv : keyLam v = none := by rw [hvpi]; rfl
    have hkappv : keyApp v = none := by rw [hvpi]; rfl
    have hgenv : inGen v = false := by rw [hvpi]; rfl
    have hfixn : genFixed entv.node = false := by rw [hnodev, hvpi]; rfl
    have hvarn : genVar entv.node = false := by rw [hnodev, hvpi]; rfl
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
    have hput : HotOK keyPi (cutTo x.st (h + sz))
        (img.tpi.put (img.tpi.walk (img.tpi.home (hotKey2 img h)) d) h) := by
      refine HotOK.put_at hinv.tables.tpi hwfc hkeyv ?_ (by rw [cutTo_top]; omega) hd hz0
        (fun e he => hmiss e he) hroomc
      intro q
      rw [cutTo_top]
      by_cases hq : (q : Nat) = h
      · have hqh : q = h := hq
        rw [if_pos hq, hqh]
        exact hat
      · rw [if_neg hq]
        exact hagree q hq
    have hcl : kindCount x.st (h + sz) keyLam = kindCount x.st h keyLam := by
      have hstep := nodeCount_step2 (p := fun w => (keyLam w).isSome) hok.1.wf2 hentv hszn
      rw [kindCount, kindCount, hstep, hnodev, hklamv]
      rfl
    have hcp : kindCount x.st (h + sz) keyApp = kindCount x.st h keyApp := by
      have hstep := nodeCount_step2 (p := fun w => (keyApp w).isSome) hok.1.wf2 hentv hszn
      rw [kindCount, kindCount, hstep, hnodev, hkappv]
      rfl
    have hcg : genCount x.st (h + sz) = genCount x.st h := by
      have hstep := nodeCount_step2 (p := inGen) hok.1.wf2 hentv hszn
      rw [genCount, genCount, hstep, hnodev, hgenv]
      rfl
    have hroom : RoomOK2 x.st (h + sz) x.img
        { img with tpi := img.tpi.put (img.tpi.walk (img.tpi.home (hotKey2 img h)) d) h } x.g g :=
      { count_pi := by
          show img.tpi.count + 1 = kindCount x.st (h + sz) keyPi
          rw [hcount, hinv.room.count_pi]
        count_lam := by rw [hcl]; exact hinv.room.count_lam
        count_app := by rw [hcp]; exact hinv.room.count_app
        count_gen := by rw [hcg]; exact hinv.room.count_gen
        limit_pi := hinv.room.limit_pi
        limit_lam := hinv.room.limit_lam
        limit_app := hinv.room.limit_app
        limit_gen := hinv.room.limit_gen }
    xcut (Cut2.next { img with tpi := img.tpi.put (img.tpi.walk (img.tpi.home (hotKey2 img h)) d) h }
      g h sz)
    · refine ⟨⟨⟨hrsp, hsaved, hdf, hkept, haccF, hretok, hargsF⟩, hrdi, hr8, hr9, hle, htiles⟩,
        ?_, (by rw [← hszn]; exact hrestv), hsz1, hrsi, hlt⟩
      refine ScanInv2.step_tabled hinv hok.1.wf2 hok.1.arena hentv hszn rfl rfl rfl rfl
        (HotOK.grow hinv.tables.tapp hagree hnone (fun v' hv' => by rw [hsame v' hv']; exact keyAppL_none hkappv))
        (HotOK.grow hinv.tables.tlam hagree hnone (fun v' hv' => by rw [hsame v' hv']; exact hklamv))
        hput
        (GenOK.grow hinv.tables.tgen hagree hnone (fun v' hv' => by rw [hsame v' hv']; exact hgenv))
        ⟨rfl, rfl⟩ ⟨rfl, rfl⟩ ⟨rfl, rfl⟩ ⟨rfl, rfl⟩ ?_ ?_ ?_ ?_ hroom
      · intro hx
        rw [hfixn] at hx
        exact Bool.noConfusion hx
      · intro hx
        rw [hvarn] at hx
        exact Bool.noConfusion hx
      · intro n hn
        rw [hnodev, hvpi] at hn
        simp at hn
      · show NatBitOK _ entv.node
        rw [hnodev, hvpi]
        trivial
    · rw [hr11, hix, setWidth32_toNat hrdi, ofNat64_room_pred _ _ hroomc] at hm
      simp only [cutCells2, StoreCells2, HotCellsLam2, HotCellsPi2, HotCellsApp2, HotCells]
      simp only [HotImg.put_n, hput_base, hput_lg, hput_count, hput_limit, hput_slots]
      simp only [HotImg.n] at hm ⊢
      xsep hm
    · have h3 : v.units = 3 := by rw [hvpi]; rfl
      exact next_lt_room (by omega) hspan

end ConLecheX86.F2.Flush.Rehash
