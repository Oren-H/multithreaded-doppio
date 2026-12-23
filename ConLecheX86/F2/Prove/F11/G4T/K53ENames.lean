import ConLecheX86.F2.Prove.F11.G4T.K53Names
import ConLecheX86.F2.Prove.F11.G4T.K53ECuts
import ConLecheX86.F2.Prove.F11.G4T.K53EMacros
import ConLecheX86.F2.Prove.F11.DmatchTcmEC
import ConLecheX86.F2.Gen.OpenIf
import ConLecheX86.F2.Prove.F7.KPadsKeptLaws

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Model.Ind ConLecheX86.Prove.Store
open_if_ns ConLecheX86.Prove.F7
open_if_ns ConLecheX86.F2.Prove.Store ConLecheX86.F2.Prove.F7
open ConLecheX86.Prove.F11
open_if_ns ConLecheX86.F2.Prove.F11
open ConLecheX86.Prove.F9 (pointsToWords32RO words32RO_splitB)

namespace ConLecheX86.F2.Prove.F11.G4T.K53
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F11.G4T ConLecheX86.Prove.F11.G4T.K53

section NamesE

variable (T : TierI) [XHost]

set_option maxHeartbeats 8000000 in
theorem r_namesE {k : Nat} (hk : XInfixAt ConLecheX86.F2.Prove.F11.G4T.K53Erase.k53Code k) {nd ndn ndt : Nat} (hn1 : 160 + ndn ≤ nd)
    (hn2 : 160 + ndt ≤ nd)
    (hno : (nestOccRK T ndn).Meets 0 (Kraken.Labels.label! "ib_nest_occ"))
    (htc : (ConLecheX86.F2.Prove.F11.Dmatch.TcmEC.tcmEC T ndt).Meets 0 (Kraken.Labels.label! "ib_target_class_match"))
    (x : IArgs T Args) (R : SepProp) (ra : Int64) (t : MachineData) (lh us' : Handle) (la : List Handle)
    (tA tj : BitVec 64) (app : Handle) (σi : RState) (xi : KImg T.V) (φi : Nat) (i : Nat)
    (ns : List (BitVec 32)) (w : FrW) :
    (cutsE T nd x R ra t).Region ((k53EC T nd).Outcome 0 x R ra t)
      (.names lh us' la tA tj app σi xi φi i ns w) := by
  xenter hk
  obtain ⟨⟨hsp, hbx, hbp, h14, h15, hdf, hkept⟩, hfix, hok, hrcx, hrdi, hrax, hrsi, henv⟩ := hpre
  simp only [MemC, JApp, Lst]
  xrun hk
  case h.hf =>
    rename_i hne
    have hle := hok.hle
    have hlt : i < x.a.p.k := by
      have h1 := beq_eq_false_iff_ne.1 hne
      have : s.regs.rcx.toBitVec.toNat ≠ s.regs.rdi.toBitVec.toNat := fun h => h1 (BitVec.eq_of_toNat_eq h)
      omega
    obtain ⟨-, -, -, -, -, -, -, -, ⟨-, hshk, -, hmsn⟩, -⟩ := hfix.regs
    have h5 : 5 * i < x.a.mw.length := by rw [hmsn.1]; omega
    have ea : shMembers x.a.hdr + BitVec.ofNat 64 (8 * (5 * i)) = s.regs.rsi.toBitVec := by
      rw [hrsi, show 8 * (5 * i) = 40 * i by omega]
    have hrd : RdOK s.regs.rsi.toBitVec 4 := by
      rw [← ea]; exact hfix.cok.1.2.sub _ _ (by rw [hmsn.1]; omega)
    have htjk := hok.htjk
    have htMj := hok.htMj
    have hrtA := hok.hrtA
    have hrl := x.rl.isLt
    have hr8 := ConLecheX86.F2.Prove.F11.G4T.K53Erase.le_round8 (4 * x.a.p.k)
    have e4 : s.regs.rax.toBitVec + s.regs.rcx.toBitVec * 4#64 =
        x.rt + BitVec.ofNat 64 (tj.toNat - x.rt.toNat + 4 * i) := by
      apply BitVec.eq_of_toNat_eq
      rw [hrax]; simp only [BitVec.toNat_add, BitVec.toNat_mul, BitVec.toNat_ofNat, hrcx]
      omega
    have hwr : WrOK (s.regs.rax.toBitVec + s.regs.rcx.toBitVec * 4#64) 4 := by
      rw [e4]; exact hfix.racc.2.2.2.sub _ _ (by omega)
    simp only [CellsU]
    rw [WordList.wordsRO_cell (shMembers x.a.hdr) x.a.mw (5 * i) h5, ea, ← hrax]
    have hb : s.regs.rcx.toBitVec.toNat < ns.length := by rw [hrcx, hok.hlen]; exact hlt
    simp only [IbList]
    xrun hk
    have hset : ∀ j, j < i + 1 →
        ((ns.set i (BitVec.setWidth 32 (x.a.mw.getD (5 * i) 0#64))).getD j 0#32).toNat =
          x.a.p.memberNames.getD j 0 := by
      intro j hj
      have hi : i < ns.length := by rw [hok.hlen]; exact hlt
      rw [List.getD_eq_getElem?_getD, List.getElem?_set]
      by_cases hji : i = j
      · subst hji
        simp only [ite_true, hi, Option.getD_some]
        exact hmsn.2 i hlt
      · simp only [hji, ite_false]
        rw [← List.getD_eq_getElem?_getD]
        exact hok.hnames j (by omega)
    xcut (.names lh us' la tA tj app σi xi φi (i + 1)
      (ns.set i (BitVec.setWidth 32 (x.a.mw.getD (5 * i) 0#64))) w)
    · refine ⟨⟨hsp, hbx, hbp, h14, h15, hdf, hkept⟩, hfix,
        { hok with hlen := by rw [List.length_set]; exact hok.hlen, hle := hlt, hnames := hset }, ?_, hrdi,
        hrax, ?_, henv⟩
      · show (s.regs.rcx.toBitVec + 1#64).toNat = i + 1
        rw [BitVec.toNat_add, hrcx]; simp only [BitVec.toNat_ofNat]; omega
      · show s.regs.rsi.toBitVec + 40#64 = shMembers x.a.hdr + BitVec.ofNat 64 (40 * (i + 1))
        rw [hrsi, BitVec.add_assoc]; congr 1
        rw [show (40#64 : BitVec 64) = BitVec.ofNat 64 40 from rfl, BitVec.ofNat_add_ofNat]; congr 1
    · rw [hrcx, hrax] at hm
      rw [← ea, ← WordList.wordsRO_cell _ _ _ h5] at hm
      simp only [MemC, JApp, Lst, CellsU, IbList, List.length_set]
      xsep hm
    · omega
  case ht =>
    rename_i heq
    have hik : i = x.a.p.k := by rw [← hrcx, ← hrdi, heq]
    subst hik
    obtain ⟨-, hrsi0, -, -, -, -, -, -, ⟨hhl, hshk, hshl, hmsn⟩, hftsl, hplv, hdec, -, -, -, hlfts, hlpfvs,
      hlds⟩ := hfix.regs
    have hneed := hfix.need
    have hrl := t.regs.rsp.toBitVec.isLt
    have h152 : (t.regs.rsp.toBitVec - 152#64).toNat = t.regs.rsp.toBitVec.toNat - 152 := by
      simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; omega
    obtain ⟨hsr, hsw⟩ := hfix.area.guard (slack := 152) (by omega)
    have ht : t.regs.rsp.toBitVec - BitVec.ofNat 64 152 = s.regs.rsp.toBitVec := by rw [hsp]
    rw [ht] at hsr hsw
    have hrb : RdOK s.regs.rbx.toBitVec 4 := by
      rw [hbx]; exact hfix.cok.1.1.within (by rw [BitVec.sub_self, BitVec.toNat_zero, hhl]; decide)
    have hhl0 : 0 < x.a.hdr.length := by rw [hhl]; decide
    simp only [CellsU, Fr]
    rw [← hbx]
    xrun hk
    have hwf : σi.store.WF2 := hok.himg.rep.1.wf2
    have happ32 : app < 2 ^ 32 := ConLecheX86.F2.Prove.F7.LiveE.lt32 hwf hok.hlive
    have hlen := hok.hlen
    have htjk := hok.htjk
    have htMj := hok.htMj
    have hrtA := hok.hrtA
    have hrlx := x.rl.isLt
    have hr8k := ConLecheX86.F2.Prove.F11.G4T.K53Erase.le_round8 (4 * x.a.p.k)
    have hr8 := ConLecheX86.F2.Prove.F11.G4T.K53Erase.le_round8 (4 * la.length)
    have hs152 : s.regs.rsp.toBitVec.toNat = t.regs.rsp.toBitVec.toNat - 152 := by rw [hsp]; exact h152
    have hal16 := hfix.al
    have harea' : StackArea x.lo (s.regs.rsp.toBitVec - 8#64) := by
      have := hfix.area.below (n := 160) (by omega)
      rwa [show t.regs.rsp.toBitVec - BitVec.ofNat 64 160 = s.regs.rsp.toBitVec - 8#64 by rw [hsp]; bv_omega]
        at this
    have h14' : s.regs.r14.toBitVec = x.S := by rw [h14]; exact hfix.S
    have h15' : s.regs.r15.toBitVec = x.B := by rw [h15]; exact hfix.B
    have hxa : RdOK tj (4 * ns.length) := by
      refine RdOK.within_wr hfix.racc.2.2.2 ?_
      have := x.rt.isLt; have := tj.isLt
      rw [BitVec.toNat_sub, hlen]; omega
    xcallK hno with (⟨x.S, x.B, x.fe, xi, σi, φi, false, x.lo, x.lim, ⟨tj, ns, 0, 0, app⟩⟩ :
      KArgs T.V NestOccRArgs) (frame := F1)
    case hmem =>
      simp only [ConLecheX86.F2.Prove.F7.KAt, NestOccRArgs.cells]
      xent
    case h14 => exact h14'
    case h15 => exact h15'
    case hregs =>
      refine ⟨?_, ?_, ?_, ?_, ?_, hok.hlive, ?_⟩
      · show w.f104 = tj; exact hok.hnA
      · show (BitVec.setWidth 64 (BitVec.setWidth 32 (x.a.hdr.getD 0 0#64 >>> 0))).toNat = ns.length
        have := hshk
        simp only [ShK, lo32, BitVec.toNat_setWidth] at this
        simp only [BitVec.ushiftRight_zero, BitVec.toNat_setWidth, Nat.reducePow]
        omega
      · rfl
      · rfl
      · show (BitVec.setWidth 64 (BitVec.setWidth 32 w.f96)).toNat = app
        simp only [BitVec.toNat_setWidth]; rw [hok.happ, Nat.mod_eq_of_lt happ32, Nat.mod_eq_of_lt (Nat.lt_trans happ32 (by decide))]
      · show ns.length < 2 ^ 60
        have := hshk
        simp only [ShK, lo32, BitVec.toNat_setWidth] at this
        have h32 : ns.length < 2 ^ 32 := by omega
        exact Nat.lt_of_lt_of_le h32 (Nat.pow_le_pow_right (by decide) (by decide))
    case hrep => exact hok.himg.rep
    case hn => exact Nat.le_trans hok.himg.φle hfix.top
    case htop => exact Nat.le_trans hok.himg.φle hfix.top
    case hlo => exact hfix.slack
    case hneed => show x.lo.toNat + ndn + 8 ≤ s.regs.rsp.toBitVec.toNat; omega
    case hacc => exact hok.himg.acc
    case hxacc => exact hxa
    case harea => exact harea'
    case hal => show s.regs.rsp.toBitVec.toNat % 16 = 0; omega
    case hdf => first | rfl | exact hdf
    case hend =>
      intro ra' a' s' hg' hm'
      refine Runs.done (Or.inl (ConLecheX86.F2.Prove.F11.ibEC.out_end_of T hg' ?_ ?_ hkept ?_))
      · rw [F7.callEntry_r14]; exact h14
      · rw [F7.callEntry_r15]; exact h15
      · simp only [← sepConj_assoc] at hm'
        exact SepProp.Satisfies.mono (sepConj_mono_left (entails_anyHeap _)) hm'
    case hret =>
      intro s1 v1 σ1 x1 φ1 hm1 hres1 hrep1 hgeo1 hext1 hφ1 hext1_pk
      have hrax1 : s1.regs.rax.toBitVec.toNat = v1.toNat := hres1
      have hgeo1' : KGeom T.V xi x1 := hgeo1
      have hext1' : σi.store.Ext σ1.store := hext1
      have hext1'_pk := hext1_pk
      have hφ1' : φ1 ≤ φi := hφ1
      have hnm : IbList.hs ns = x.a.p.memberNames :=
        nm_names_eq hlen (by simp [BlockShape.memberNames, BlockShape.k]) hok.hnames
      have hm1' : @nestOcc RState T.I x.a.p.memberNames 0 0 app σi = .ok (v1, σ1) := by
        rw [← hnm]; exact hm1
      have himg1 : ImgOK T x σ1 x1 φ1 := ⟨hrep1, ConLecheX86.F2.Prove.F11.IGeom.trans T hok.himg.geo (ConLecheX86.F2.Prove.F11.IGeom.of_kgeom T hgeo1'),
        hok.himg.acc.of_geom hgeo1', hok.himg.ext.trans hext1', Nat.le_trans hφ1' hok.himg.φle, (ConLecheX86.F2.Prove.F7.KPadsKept.trans (hok.himg.ext) hext1' hok.himg.ext_pk hext1'_pk)⟩
      simp only [ConLecheX86.F2.Prove.F7.KAt, NestOccRArgs.cells]
      xrun hk
      ·
        rename_i hz
        have hv1 : v1 = false := by
          cases v1
          · rfl
          · exfalso; simp only [Bool.toNat_true] at hrax1
            have := congrArg BitVec.toNat hz
            simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat] at this
            omega
        subst hv1
        xcut (.fls σ1 x1 φ1 (nx tj x.a.p.k) w)
        · exact ⟨⟨hsp, hbx, hbp, h14, h15, rfl, hkept⟩, hfix,
            ⟨by rw [hok.hmodel]; exact kNest_false T hm1', himg1, hok.htop⟩, hgeo1'.2.2.1.trans henv⟩
        · rw [← hlen] at hm ⊢
          refine SepProp.Satisfies.mono (SepProp.entails_trans ?_ (nm_emem T x t ra R s.regs.rsp.toBitVec x1 φ1
            la tA tj ns w hrtA htMj (by rw [hlen]; omega))) hm
          simp only [MemC, JApp, Lst, Fr, IbRoom, IbList, CellsU]
          rw [hbx]
          xent
        · omega
      ·
        rename_i hnz
        have hv1 : v1 = true := by
          cases v1
          · exfalso; simp only [Bool.toNat_false] at hrax1
            have h0 : BitVec.setWidth 32 s1.regs.rax.toBitVec = 0#32 := by
              apply BitVec.eq_of_toNat_eq; rw [BitVec.toNat_setWidth, hrax1]; rfl
            rw [h0] at hnz; exact absurd hnz (by decide)
          · rfl
        subst hv1
        obtain ⟨I', hvi⟩ := hok.hhead
        have hv1' : σ1.store.viewE? lh = some (.const I' us') := hext1'.viewE? hvi
        have hwf1 : σ1.store.WF2 := hrep1.1.wf2
        obtain ⟨-, hfl, -, hl2, hl32⟩ := ConLecheX86.Prove.Store.live_facts2 hrep1.1 hv1'
        have hw1 : u64At x1.img.us (lh + 2) = pack I' us' := hfl
        obtain ⟨hIl, hul⟩ := nm_const_kids hwf1 hv1'
        have hval : x1.img.us.getD (w.f56.toNat + 3) 0#32 = BitVec.ofNat 32 us' := by
          rw [hok.hlh]; exact unit_hi32 hw1 (by omega) (by omega)
        have hu4 := const_units4 I' us'
        have hidx1 : w.f56.toNat + 3 < x1.img.us.length := by rw [hok.hlh]; omega
        have hBw : WrOK s.regs.r15.toBitVec (4 * x1.img.us.length) := by rw [h15']; exact himg1.acc.1.2.1
        have hBr : RdOK s.regs.r15.toBitVec (4 * x1.img.us.length) := X86WP.RdOK.of_wr hBw
        clear hBw
        simp only [ConLecheX86.F2.Prove.F7.KCells, StoreCells2]
        rw [show X86WP.Heap.pointsToWords32 x.B x1.img.us = X86WP.Heap.pointsToWords32 s.regs.r15.toBitVec x1.img.us by
          rw [h15']]
        xrun hk
        have hc32s : G0.cells32 la = G0.cells32 (la.take x.a.Mc.nPc) ++ G0.cells32 (la.drop x.a.Mc.nPc) := by
          unfold G0.cells32; rw [← List.map_append, List.take_append_drop]
        have hsplitLA : IbList tA (G0.cells32 la) = IbList tA (G0.cells32 (la.take x.a.Mc.nPc)) ∗
            IbList (tA + BitVec.ofNat 64 (4 * (G0.cells32 (la.take x.a.Mc.nPc)).length))
              (G0.cells32 (la.drop x.a.Mc.nPc)) := by
          rw [hc32s]; exact WordList.words32_append _ _ _
        have hdl : (la.take x.a.Mc.nPc).length ≤ la.length := by rw [List.length_take]; exact Nat.min_le_right _ _
        have hcl : (G0.cells32 (la.take x.a.Mc.nPc)).length = (la.take x.a.Mc.nPc).length := by
          simp [G0.cells32]
        have hd32 : ∀ h ∈ la.take x.a.Mc.nPc, h < 2 ^ 32 := fun h hh =>
          ConLecheX86.F2.Prove.F7.LiveE.lt32 hwf (hok.hliveA h (List.mem_of_mem_take hh))
        have hmapd : (G0.cells32 (la.take x.a.Mc.nPc)).map BitVec.toNat = la.take x.a.Mc.nPc := by
          unfold G0.cells32; rw [List.map_map]
          refine (List.map_congr_left (g := id) ?_).trans (List.map_id _)
          intro h hh
          simp only [Function.comp, BitVec.toNat_ofNat, id]; exact Nat.mod_eq_of_lt (hd32 h hh)
        have hrdA : RdOK tA (4 * (G0.cells32 (la.take x.a.Mc.nPc)).length) := by
          refine RdOK.within_wr hfix.racc.2.2.2 ?_
          have := x.rt.isLt; have := tA.isLt
          rw [BitVec.toNat_sub, hcl]; omega
        rw [h15', hbx, hsplitLA]
        k53e_lend (fun _ _ _ _ _ => SepProp.NoRO.pure _) htc with
          (⟨x.S, x.B, x.fe, x1, σ1, φ1, x.lo, x.lim, x.rb, nx tj x.a.p.k, x.rl,
            ⟨x.a.mode, x.a.p, x.a.lv, x.a.pA, x.a.hdr, x.a.mw, x.a.ftA, x.a.fts, x.a.mA, x.a.Mc, us', tA,
              la.take x.a.Mc.nPc⟩⟩ : IArgs T ConLecheX86.Prove.F11.TargetClassMatch.Args)
          (X86WP.Heap.pointsToWords32 tA (G0.cells32 (la.take x.a.Mc.nPc)))
          (pointsToWords32RO tA (G0.cells32 (la.take x.a.Mc.nPc)))
          ((x.a.pA ↦₆₄ᵣ* x.a.hdr) ∗ (shMembers x.a.hdr ↦₆₄ᵣ* x.a.mw) ∗ HsRO x.a.ftA x.a.fts ∗
            (x.a.mA ↦₆₄ᵣ* x.a.tm) ∗ HsRO (tmDs x.a.tm) x.a.Mc.ds ∗ HsRO (tmPfvs x.a.tm) x.a.Mc.pfvs ∗
            CsRO (tmCtors x.a.tm) x.a.Mc.ctors ∗ NfsTblRO (tmNfs x.a.tm) x.a.Mc.nfs) (frame := F3)
        case htgt => xtgt
        case hxargs => trivial
        case hl => exact lends_words32 _ _
        case hx =>
          show _ ⊢ ConLecheX86.Prove.F11.TargetClassMatch.cells _
          unfold ConLecheX86.Prove.F11.TargetClassMatch.cells TmajRO
          refine SepProp.entails_trans ?_ (sepConj_mono_right (sepConj_mono_right (sepConj_mono_right
            (sepConj_mono_left (Entails.sepExists_right x.a.tm (SepProp.entails_refl _))))))
          dsimp only
          unfold TmajROw
          obtain ⟨-, ⟨hc3, hc4⟩⟩ := hfix.cok
          rw [pure_sepConj_of_true ⟨hc3, hc4⟩]
          refine SepProp.entails_trans (sepConj_mono_left (ConLecheX86.F2.Prove.F11.G4T.K53Erase.hsRO_intro hmapd hrdA)) ?_
          xent
        case hdup =>
          exact Lend.dup ((ROPlain.pointsToWords64RO _ _).sepConj ((ROPlain.pointsToWords64RO _ _).sepConj
            ((nm_ro_hs _ _).sepConj ((ROPlain.pointsToWords64RO _ _).sepConj ((nm_ro_hs _ _).sepConj
            ((nm_ro_hs _ _).sepConj ((nm_ro_cs _ _).sepConj (nm_ro_nfsTbl _ _))))))))
        case hmem =>
          simp only [IAt, ConLecheX86.F2.Prove.F7.KCells, StoreCells2]
          xent
        case h14 => exact h14'
        case h15 => exact h15'
        case hregs =>
          refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ⟨hhl, hshk, hshl, hmsn⟩, hftsl, nm_plv_ext himg1.ext hplv,
            nm_dec_ext himg1.ext hdec, nm_const_lvls hwf1 hv1', fun h hh => (hlfts h hh).ext himg1.ext,
            fun h hh => (hlpfvs h hh).ext himg1.ext, fun h hh => (hlds h hh).ext himg1.ext,
            fun h hh => (hok.hliveA h (List.mem_of_mem_take hh)).ext hext1'⟩
          · show s.regs.rbx.toBitVec = x.a.pA; exact hbx
          · show t.regs.rsi.toBitVec = x.a.ftA; exact hrsi0
          · show s.regs.rbp.toBitVec = x.a.mA; exact hbp
          · show (BitVec.setWidth 32 (BitVec.setWidth 64 (x1.img.us.getD (w.f56.toNat + 3) 0#32))).toNat = us'
            rw [hval]; simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat]; omega
          · show w.f80 = tA; exact hok.htA
          · show w.f88.toNat = (la.take x.a.Mc.nPc).length; exact hok.hd
        case hrep => exact hrep1
        case htop => exact Nat.le_trans himg1.φle hfix.top
        case hlo => exact hfix.slack
        case hneed => show x.lo.toNat + ndt + 8 ≤ s.regs.rsp.toBitVec.toNat; omega
        case hroom => exact hok.htop.1
        case hacc => exact himg1.acc
        case hracc => exact hfix.racc.mono hok.htop.2 hok.htop.1.le2
        case hxacc => exact hfix.cok.1
        case harea => exact harea'
        case hal => show s.regs.rsp.toBitVec.toNat % 16 = 0; omega
        case hdf => first | rfl | exact hdf
        case hend =>
          intro ra' a' s' hg' hm'
          refine Runs.done (Or.inl (ConLecheX86.F2.Prove.F11.ibEC.out_end_of T hg' ?_ ?_ hkept ?_))
          · rw [F7.callEntry_r14]; exact h14
          · rw [F7.callEntry_r15]; exact h15
          · first
            | exact any_absorb hm'
            | (simp only [← sepConj_assoc] at hm'
               exact SepProp.Satisfies.mono (sepConj_mono_left (entails_anyHeap _)) hm')
        case hret =>
          intro s2 v2 σ2 x2 φ2 rt2 hm2 hres2 hrep2 hgeo2 hacc2 hext2 hφ2 hext2_pk hrt2 hroom2 hx2
          have henv2 : x2.env = x.x.env := (show x2.env = x1.env from hx2).trans (hgeo1'.2.2.1.trans henv)
          simp only [IAt, ConLecheX86.Prove.F11.TargetClassMatch.sig, sepConj_assoc, sepConj_pure_left_comm]
          refine ConLecheX86.F2.Prove.F11.G4T.K53Erase.wpS_pureL (fun hrt2e => ?_)
          subst hrt2e
          have hm2' : @targetClassMatchF2 RState T.I x.a.mode x.fe x.a.p x.a.fts x.a.Mc.pfvs x.a.Mc.lvls x.a.Mc.ds us'
              (la.take x.a.Mc.nPc) σ1 = .ok (v2, σ2) := hm2
          have hgeo2' : IGeom T x1 x2 := hgeo2
          have hext2' : σ1.store.Ext σ2.store := hext2
          have hext2'_pk := hext2_pk
          have hφ2' : φ2 ≤ φ1 := hφ2
          xrun hk
          xcut (.ret v2 σ2 x2 φ2 (nx tj x.a.p.k) w)
          · refine ⟨⟨hsp, hbx, hbp, h14, h15, rfl, hkept⟩, hfix, ⟨?_, ⟨hrep2, ConLecheX86.F2.Prove.F11.IGeom.trans T himg1.geo hgeo2', hacc2,
              himg1.ext.trans hext2', Nat.le_trans hφ2' himg1.φle, (ConLecheX86.F2.Prove.F7.KPadsKept.trans (himg1.ext) hext2' himg1.ext_pk hext2'_pk)⟩, hok.htop⟩, hres2, henv2⟩
            rw [hok.hmodel, kNest_true T hm1']; exact hm2'
          · rw [← hlen] at hm ⊢
            refine SepProp.Satisfies.mono (SepProp.entails_trans ?_ (nm_emem T x t ra R s.regs.rsp.toBitVec x2 φ2
              la tA tj ns w hrtA htMj (by rw [hlen]; omega))) hm
            simp only [MemC, JApp, Lst, Fr, IbRoom, CellsU]
            rw [hsplitLA]
            simp only [IbList]
            xent
          · omega

/-- **`RegNamesE`** from `ib_nest_occ`'s contract and the class match at `tcmEC`: `r_namesE` at every frame. -/
theorem regNames_ofE {k : Nat} (hk : XInfixAt ConLecheX86.F2.Prove.F11.G4T.K53Erase.k53Code k) {nd ndn ndt : Nat} (hn1 : 160 + ndn ≤ nd)
    (hn2 : 160 + ndt ≤ nd) (hno : (nestOccRK T ndn).Meets 0 (Kraken.Labels.label! "ib_nest_occ"))
    (htc : (ConLecheX86.F2.Prove.F11.Dmatch.TcmEC.tcmEC T ndt).Meets 0 (Kraken.Labels.label! "ib_target_class_match")) :
    RegNamesE T nd :=
  fun x R ra t lh us' la tA tj app σi xi φi i ns w =>
    r_namesE T hk hn1 hn2 hno htc x R ra t lh us' la tA tj app σi xi φi i ns w

end NamesE

end ConLecheX86.F2.Prove.F11.G4T.K53
