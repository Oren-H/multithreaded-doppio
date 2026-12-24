import ConLecheX86.F2.Prove.F7.StructEtaFullEntryB2Goals2
import ConLecheX86.F2.Prove.Env.Base
import ConLecheX86.F2.Prove.Env.Contracts
import ConLecheX86.F2.Prove.Env.Step
import ConLecheX86.F2.Prove.Env.View
import ConLecheX86.F2.Prove.F5.Spine2
import ConLecheX86.F2.Prove.F5.SpineC2
import ConLecheX86.F2.Prove.F7.EnvKView
import ConLecheX86.F2.Prove.F7.G7aEtaCode
import ConLecheX86.F2.Prove.F7.G7aEtaSpec
import ConLecheX86.F2.Prove.F7.KArm
import ConLecheX86.F2.Prove.F7.KCall
import ConLecheX86.F2.Prove.F7.KCallX
import ConLecheX86.F2.Prove.F7.KEnv
import ConLecheX86.F2.Prove.F7.KFacts
import ConLecheX86.F2.Prove.F7.KOut
import ConLecheX86.F2.Prove.F7.KSpine
import ConLecheX86.F2.Prove.F7.Knot
import ConLecheX86.F2.Prove.F7.KPadsKeptLaws
import ConLecheX86.F2.Prove.F7.OffCycle
import ConLecheX86.F2.Model2.Copy1
import ConLecheX86.F2.Store.Views2
import ConLecheX86.F2.Gen.OpenIf
import ConLecheX86.F2.Prove.F7.FindStable
import ConLecheX86.F2.Store.GivenUnits

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Model.M3c ConLecheX86.Prove.Store ConLecheX86.Prove.Env
open_if_ns ConLecheX86.Prove.F7
open_if_ns ConLecheX86.F2.Prove.Store ConLecheX86.F2.Prove.Env ConLecheX86.F2.Prove.F7
open_if_ns ConLecheX86.Prove.F7.StructEtaFullCounts ConLecheX86.Prove.F7.StructEtaFullSuffix

namespace ConLecheX86.F2.Prove.F7.StructEtaFull
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F7.StructEtaFull

theorem declOf_stable2 {st st' : Store} {V : EnvV} {img img' : StoreImg2} {e e' : ConLecheX86.Prove.Env.EnvImg}
    (hr : ConLecheX86.F2.Prove.Env.EnvRep st V img e) (hr' : ConLecheX86.F2.Prove.Env.EnvRep st' V img' e')
    (h : Handle) : st'.declOf h = st.declOf h := by
  rcases hd : st.declOf h with _ | k
  · rcases hd' : st'.declOf h with _ | k'
    · rfl
    · obtain ⟨c, hc, hn⟩ := hr'.lt_of_decl hd'
      have := hr.own_decl k' c hc
      rw [hn, hd] at this; cases this
  · obtain ⟨c, hc, hn⟩ := hr.lt_of_decl hd
    have := hr'.own_decl k c hc
    rw [hn] at this; exact this

theorem findV_stable2 {st st' : Store} {V : EnvV} {img img' : StoreImg2} {e e' : ConLecheX86.Prove.Env.EnvImg}
    (hr : ConLecheX86.F2.Prove.Env.EnvRep st V img e) (hr' : ConLecheX86.F2.Prove.Env.EnvRep st' V img' e')
    (n : Handle) : V.findV st' n = V.findV st n := by
  have h := declOf_stable2 hr hr' n
  show (match V.ovl.find? (fun c => c.cv.name == n) with
      | some c => some c
      | none => (match st'.declOf n with | i + 1 => V.base.consts[i]? | 0 => none)) =
    (match V.ovl.find? (fun c => c.cv.name == n) with
      | some c => some c
      | none => (match st.declOf n with | i + 1 => V.base.consts[i]? | 0 => none))
  rw [h]

theorem lo_of_u64At' {us : List (BitVec 32)} {j c a : Nat} (hp : u64At us j = pack c a) (hc : c < 2 ^ 32) :
    (BitVec.setWidth 64 (us.getD j 0#32)).toNat = c := by
  have h1 := u64At_low us j; rw [hp, show (0 : BitVec 32) = 0#32 from rfl] at h1
  have h2 : (pack c a).toNat % 2 ^ 32 = c := by unfold pack; rw [BitVec.toNat_ofNat]; omega
  rw [BitVec.toNat_setWidth]; have := (us.getD j 0#32).isLt; omega

set_option maxHeartbeats 100000000 in
/-- Piece 2 of `r_entry_pf`: the reads of `wtb` and the table gates. -/
theorem r_entry_p2 (w121_hole2x1 : r_entry_X2_1) (w121_hcut : r_entry_G3) : r_entry_G2 := by
  intro _ W K k hk n hK hSL hEF hET x R ra t s m hmem hsp hsaved hdf hkept hal h14 h15 hdi hsi hdx hla hlb hrep hφn
      hφt hlim hacc harea ha32 hb32 hcs hSw hg hge h104 h112 hsr hsw hr104 harea' hal' hlo8 hsA hB hspb hbxr hbpr
      h12r h13r h14r h15r h14t h15t hget hareat hφ64 s1 na hh1 hn1 hfn1 hrax1 hrdx1 hhv1 hp1 hw2 hh32 hax1' hdx1'
      hhl c us hv1 htag1 hfl1 htv1 hb vc hvc hc32 hpk hrc s2 φ2 hφ2 _ _ _ _ hER base ws lim o Oth hraxN hdxN hlim'
      hbg hb0 hOr hEC hEA hraxN' hrb ho6 hEnv i0 i12 m12 i24 i28 m28 _ _ hb5 heq cvF2 np nf T0 hfv hfa2 hcr hnp hnf hT
      hna' aargs haa s3 tb σ3 x3 φ3 hrep3 hgeo3 hext3 hφ3 hext3_pk hrax3 hltb hmi htb32 henv3
  intro s4 wtb σ4 x4 φ4 hmw hres4 hrep4 hgeo4 hext4 hφ4 hext4_pk
  obtain ⟨hrax4, hlwtb⟩ := hres4
  have hwtb32 : wtb < 2 ^ 32 := hlwtb.lt32 hrep4.1.wf
  have henv4 : x4.env = x.x.env := by rw [hgeo4.2.2.1, henv3]
  simp only [KAt, KCells, StoreCells2, KnotWords, LimitCell, ConLecheX86.Prove.F7.FuelCell, TowerCell]
  rw [← h14, ← h15, henv4, hEnv]
  have hacc4 : KAcc (ConLecheX86.F2.Prove.F7.KView.withEnv W) x.S x.B x4 := hacc.of_geom (hgeo3.trans hgeo4)
  have hsA4 := hacc4.1
  have hB4 : RdOK s.regs.r15.toBitVec (4 * x4.img.us.length) := by rw [h15]; exact hsA4.2.1
  have hEA4 : EnvAcc x4.env := hacc4.2.2.1
  have hre4 : RdOK x4.env.eb (8 * x4.env.ews.length) := RdOK.of_wr hEA4.1
  have hgeo34 : KGeom (ConLecheX86.F2.Prove.F7.KView.withEnv W) x.x x4 := hgeo3.trans hgeo4
  have hext34 : x.σ.store.Ext σ4.store := hext3.trans hext4
  have hφ42 : φ4 ≤ x.φ := Nat.le_trans hφ4 (Nat.le_trans hφ3 hφ2)
  have hext34_pk : ConLecheX86.F2.Prove.F7.KPadsKept x.σ.store σ4.store x.x.img x4.img :=
    ConLecheX86.F2.Prove.F7.KPadsKept.trans hext3 hext4 hext3_pk hext4_pk
  have hfs : x.fe.findV σ4.store c = x.fe.findV x.σ.store c :=
    findV_stable2 hrep.2.2.1.1 hrep4.2.2.1.1 c
  have hgo := s_go_f (e := x.e) hfn1 hv1 hfv hn1 hna' hmi hmw hext34 hfs haa
  xrun hk
  refine wpS_callSpineLen (ConLecheX86.F2.Prove.F7.KView.withEnv W) (F := ?fr5) (by xtgt) hSL x x4 σ4 φ4 emp wtb
    ?mem5 ?e145 ?e155 ?erdi5 ?ehd5 ?erep5 ?eacc5 ?earea5 ?elo85 ?eal5 ?edf5 ?ret5
  case mem5 =>
    simp only [KAt, KCells, StoreCells2, KnotWords, LimitCell, ConLecheX86.Prove.F7.FuelCell, TowerCell]
    rw [← h14, ← h15, henv4, hEnv]
    xent
  case e145 => exact h14
  case e155 => exact h15
  case erdi5 => exact zx32 hrax4 hwtb32
  case ehd5 => exact hlwtb
  case erep5 => exact hrep4
  case eacc5 => exact hacc4
  case earea5 => exact harea'
  case elo85 => exact hlo8
  case eal5 => exact hal'
  case edf5 => rfl
  case ret5 =>
  intro s5 hr5
  obtain ⟨kt, hw5, hn5, hfn5, hrax5, hrdx5, hhv5⟩ := hr5
  simp only [KAt, KCells, StoreCells2, KnotWords, LimitCell, ConLecheX86.Prove.F7.FuelCell, TowerCell]
  rw [← h14, ← h15, henv4, hEnv]
  obtain ⟨vw, hvw⟩ := Option.isSome_iff_exists.mp hhv5
  obtain ⟨htagw, hflw, hpw, hw2w, hhw32⟩ := F2.Prove.F5.Spine.live_facts hrep4.1 hvw
  have hax5' : s5.regs.rax.toBitVec.toNat = kt := hrax5
  have hdx5' : s5.regs.rdx.toBitVec.toNat = hw5 := hrdx5
  have hhlw : hw5 < x4.img.us.length := by omega
  have htvw := tag_valS hrep4.1.arena hvw
  xnorm
  refine ConLecheX86.F2.Store.Given.wpS_units (B := s.regs.r15.toBitVec) (us := x4.img.us) (by xent) hB4 (fun hU => ?_)
  obtain ⟨rd0, ra0⟩ := hU.tag s5.regs.rdx.toBitVec (by rw [hdx5']; exact hhlw)
  xstep 4
  all_goals clear rd0 ra0 hU
  ·
    rename_i hbw
    rw [hdx5', htvw] at hbw
    have hncw : ∀ T us', vw ≠ .const T us' := by rintro T us' rfl; simp [tagOf] at hbw
    xcut (.fls σ4 x4 φ4)
    case pre =>
      refine ⟨?_, rfl, hkept, h14r, h15r, h14t, h15t, hget, hareat, hlim,
        hgo.trans (w_notconst hfn5 hvw hncw), hrep4, hgeo34, hext34, hφ42, hext34_pk⟩
      rw [← hspb]
    case mem =>
      refine Satisfies.mono ?_ hm
      simp only [FrameZ, KCells, StoreCells2, KnotWords, LimitCell, ConLecheX86.Prove.F7.FuelCell, TowerCell]
      rw [← h14, ← h15, ← hspb, ← hbxr, ← hbpr, ← h12r, ← h13r, henv4, hEnv]
      xent
  rename_i hbw
  rw [hdx5', htvw] at hbw
  obtain ⟨T, us', rfl⟩ : ∃ T us', vw = .const T us' := by cases vw <;> simp [tagOf] at hbw ⊢
  obtain ⟨vT, hvT⟩ := const_name hrep4.1.wf hvw
  have hT32 := (handle_bounds hrep4.1.wf hvT).2
  have hw4w : hw5 + 4 ≤ x4.img.us.length := const_units hrep4.1 hvw
  xnorm
  refine ConLecheX86.F2.Store.Given.wpS_units (B := s.regs.r15.toBitVec) (us := x4.img.us) (by xent) hB4 (fun hU1 => ?_)
  obtain ⟨rd1, ra1⟩ := hU1.unit s5.regs.rdx.toBitVec 12 3 rfl (by rw [hdx5']; omega)
  xstep 2
  refine ConLecheX86.F2.Store.Given.wpS_units (B := s.regs.r15.toBitVec) (us := x4.img.us) (by xent) hB4 (fun hU2 => ?_)
  obtain ⟨rd2, ra2⟩ := hU2.unit s5.regs.rdx.toBitVec 8 2 rfl (by rw [hdx5']; omega)
  xrun hk
  clear rd1 ra1 hU1 rd2 ra2 hU2
  clear hw4w
  have hpkw : u64At x4.img.us (hw5 + 2) = pack T us' := hflw
  have hrT : (BitVec.setWidth 64 (x4.img.us.getD (s5.regs.rdx.toBitVec.toNat + 2) 0#32)).toNat = T := by
    rw [hdx5']; exact lo_of_u64At' hpkw hT32
  have hEA : EnvAcc x.x.env := hacc.2.2.1
  have hre : RdOK x.x.env.eb (8 * x.x.env.ews.length) := RdOK.of_wr hEA.1
  have hER4 : EnvRep σ4.store x.fe x4.img x4.env := hrep4.2.2.1.1
  refine wpS_callEnvFindTable W (F := ?fr6) (by xtgt) hET x x4 σ4 φ4 emp T ?mem6 h14 h15 hrT ⟨vT, hvT⟩
    hrep4 hacc4 harea' hlo8 hal' rfl ?ret6
  case mem6 =>
    simp only [KAt, KCells, StoreCells2, KnotWords, LimitCell, ConLecheX86.Prove.F7.FuelCell, TowerCell]
    rw [← h14, ← h15, henv4, hEnv]
    xent
  case ret6 =>
  intro s6 hta6
  simp only [KAt, KCells, StoreCells2, KnotWords, LimitCell, ConLecheX86.Prove.F7.FuelCell, TowerCell]
  rw [show (ConLecheX86.F2.Prove.F7.KView.withEnv W).envCells x.S x.B x4.env = EnvCells x.S x4.env from rfl]
  simp only [EnvCells]
  rw [← h14, ← h15]
  unfold TableAns at hta6
  cases hft : x.fe.findTableV σ4.store T with
  | none =>
    simp only [hft] at hta6
    have hax6 : s6.regs.rax.toBitVec = 0#64 := hta6.1
    xstep 2
    rotate_left 1
    ·
      rename_i hz
      rw [hax6] at hz
      exact absurd hz (by decide)
    xcut (.fls σ4 x4 φ4)
    case pre =>
      refine ⟨?_, rfl, hkept, h14r, h15r, h14t, h15t, hget, hareat, hlim,
        hgo.trans (w_notable hfn5 hvw hft), hrep4, hgeo34, hext34, hφ42, hext34_pk⟩
      rw [← hspb]
    case mem =>
      refine Satisfies.mono ?_ hm
      simp only [FrameZ, KCells, StoreCells2, KnotWords, LimitCell, ConLecheX86.Prove.F7.FuelCell, TowerCell]
      rw [show (ConLecheX86.F2.Prove.F7.KView.withEnv W).envCells x.S x.B x4.env = EnvCells x.S x4.env from rfl]
      simp only [EnvCells]
      rw [← h14, ← h15, ← hspb, ← hbxr, ← hbpr, ← h12r, ← h13r]
      xent
  | some tbl =>
    simp only [hft] at hta6
    obtain ⟨⟨oT, pT, cT, hrcx, hrdx6, hrax6, hcrT, hnameT, hkindT, hc5, hp0, hpt, htab⟩, oT', cT', hrdx6',
      hcrT', hfT⟩ := hta6
    have heg := hER4.eb_geom
    have hetl := hER4.et_le
    have ho6T := hcrT.1
    have ho6T' := hcrT'.1
    have hoo : oT' = oT := by
      have hz := congrArg BitVec.toNat (hrdx6'.symm.trans hrdx6)
      simp only [BitVec.toNat_add, BitVec.toNat_ofNat] at hz
      omega
    subst hoo
    obtain ⟨cvT, capsF2, rfl⟩ := kind4 hcrT' hkindT
    have hbit : BitIs (x4.env.ews.getD oT' 0) 16 capsF2.eta := hcrT'.2.2.2.2.2.1
    have hrdxN : s6.regs.rdx.toBitVec.toNat = x4.env.eb.toNat + 8 * oT' := by
      have hz : s6.regs.rdx.toBitVec = x4.env.eb + BitVec.ofNat 64 (8 * oT') := hrdx6
      rw [hz, BitVec.toNat_add, BitVec.toNat_ofNat]; omega
    have htw : pT + 2 ≤ x4.env.et := by unfold tableWords at hpt; omega
    have hraxN6 : s6.regs.rax.toBitVec.toNat = x4.env.eb.toNat + 8 * pT := by
      have hz : s6.regs.rax.toBitVec = x4.env.eb + BitVec.ofNat 64 (8 * pT) := hrax6
      rw [hz, BitVec.toNat_add, BitVec.toNat_ofNat]; omega
    have iD : (s6.regs.rdx.toBitVec - x4.env.eb).toNat / 8 = oT' := by
      rw [BitVec.toNat_sub, hrdxN]; omega
    have iA : (s6.regs.rax.toBitVec - x4.env.eb).toNat / 8 = pT := by
      rw [BitVec.toNat_sub, hraxN6]; omega
    have iA1 : (s6.regs.rax.toBitVec + 8#64 - x4.env.eb).toNat / 8 = pT + 1 := by
      rw [BitVec.toNat_sub, BitVec.toNat_add, hraxN6]; simp only [BitVec.toNat_ofNat]; omega
    have iA4 : (s6.regs.rax.toBitVec + 4#64 - x4.env.eb).toNat / 8 = pT := by
      rw [BitVec.toNat_sub, BitVec.toNat_add, hraxN6]; simp only [BitVec.toNat_ofNat]; omega
    have mA4 : (s6.regs.rax.toBitVec + 4#64 - x4.env.eb).toNat % 8 = 4 := by
      rw [BitVec.toNat_sub, BitVec.toNat_add, hraxN6]; simp only [BitVec.toNat_ofNat]; omega
    have iD12 : (s6.regs.rdx.toBitVec + 12#64 - x4.env.eb).toNat / 8 = oT' + 1 := by
      rw [BitVec.toNat_sub, BitVec.toNat_add, hrdxN]; simp only [BitVec.toNat_ofNat]; omega
    have mD12 : (s6.regs.rdx.toBitVec + 12#64 - x4.env.eb).toNat % 8 = 4 := by
      rw [BitVec.toNat_sub, BitVec.toNat_add, hrdxN]; simp only [BitVec.toNat_ofNat]; omega
    have hctor : tbl.ctor = Store.fld (x4.env.ews.getD pT 0#64) 0 32 := by rw [← htab]; rfl
    have hnpT : tbl.numParams = Store.fld (x4.env.ews.getD (pT + 1) 0#64) 0 32 := by rw [← htab]; rfl
    have hnfT : tbl.numFields = Store.fld (x4.env.ews.getD pT 0#64) 32 32 := by rw [← htab]; rfl
    obtain ⟨targs, hta⟩ := appArgs_of_num (acc := []) hn5
    have htlen : targs.length = kt := by
      have hz := appArgs_length hta hn5; simp at hz; omega
    obtain ⟨lus', hvlus'⟩ := viewLs_of_decLs (const_dec hrep4.1.wf hvw).2
    obtain ⟨hwus', hus'32, hlus'33, hus'2⟩ := ls_facts hrep4.1 hvlus'
    have hlsn : σ4.store.lsLen? us' = some lus'.length := by
      simp only [Store.lsLen?, hvlus', Option.map_some]
    have hltT : ListAt x4.env.ews x4.env.et (Store.fld (x4.env.ews.getD (oT' + 1) 0#64) 32 32) cvT.lps :=
      hcrT'.2.2.1
    have hlcC : ListAt ws lim (Store.fld (ws.getD (o + 1) 0#64) 32 32) cvF2.lps := hcr.2.2.1
    xstep 1
    w121_cut_close w121_hole2x1

end ConLecheX86.F2.Prove.F7.StructEtaFull
