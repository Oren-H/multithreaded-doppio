import ConLecheX86.F2.Prove.F11.Tbl.RecFirePinLib
import ConLecheX86.F2.Prove.F11.G2.Forms
import ConLecheX86.F2.Prove.F11.G4Callees
import ConLecheX86.F2.Prove.F11.KCallO
import ConLecheX86.F2.Prove.F11.KCallees
import ConLecheX86.F2.Prove.F11.LeafForm
import ConLecheX86.F2.Prove.F11.Nest.EForm
import ConLecheX86.F2.Prove.F11.StreamForm
import ConLecheX86.F2.Prove.F11.Tbl.Code
import ConLecheX86.F2.Prove.F11.Tbl.Contracts
import ConLecheX86.F2.Prove.F11.Tbl.RecFireCuts
import ConLecheX86.F2.Prove.F11.Tbl.RecFireModel
import ConLecheX86.F2.Prove.F11.Tier
import ConLecheX86.F2.Prove.F11.TierCall
import ConLecheX86.F2.Prove.F11.TierKeep
import ConLecheX86.F2.Prove.F11.TierKeepW
import ConLecheX86.F2.Prove.F11.View
import ConLecheX86.F2.Prove.F7.KArm
import ConLecheX86.F2.Prove.F7.KCall
import ConLecheX86.F2.Prove.F7.KFacts
import ConLecheX86.F2.Prove.F7.KOut
import ConLecheX86.F2.Prove.F7.Knot
import ConLecheX86.F2.Prove.F7.OffCycle
import ConLecheX86.F2.Prove.Store.BvarView
import ConLecheX86.F2.Prove.Store.GenView
import ConLecheX86.F2.Prove.Store.MakerC
import ConLecheX86.F2.Prove.F9.PinListPass2Spec
import ConLecheX86.F2.Gen.OpenIf
import ConLecheX86.F2.Gen.HideBV
import ConLecheX86.F2.Prove.F7.KPadsKeptLaws

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Model.Ind ConLecheX86.Prove.Store
open_if_ns ConLecheX86.Prove.F7
open ConLecheX86.Prove.F11
open_if_ns ConLecheX86.F2.Prove.Store ConLecheX86.F2.Prove.F7 ConLecheX86.F2.Prove.F11
open_if_ns ConLecheX86.Prove.F11.G2
open_if_ns ConLecheX86.F2.Prove.F11.G2
open ConLecheX86.Prove.F11.Leaf (u32s LiveNm)

namespace ConLecheX86.F2.Prove.F11.Tbl.RecFire
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F11.Tbl ConLecheX86.Prove.F11.Tbl.RecFire

open ConLecheX86.F2.Prove.F11.Tbl.RecFireCode (code)

theorem pd_sub1 {n : Nat} (h1 : 1 ≤ n) (h2 : n < 2 ^ 64) :
    BitVec.ofNat 64 n - 1#64 = BitVec.ofNat 64 (n - 1) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_sub, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
  omega

/-- The first four bytes of an owned region. -/
theorem pd_cut4 (r : BitVec 64) (n : Nat) (h : 4 ≤ n) (hn : n ≤ 2 ^ 64) :
    memRegion r n = memRegion r 4 ∗ memRegion (r + 4#64) (n - 4) := by
  have := memRegion_split r 4 (n - 4) (by omega)
  rw [show 4 + (n - 4) = n by omega] at this
  exact this

/-- The free cells after one more pin: `4 (d + 1)` bytes less is `4 d` and then `4` less. -/
theorem pd_sz4 (fb d n : Nat) (h : n = d + 1) : fb - 8 - 4 * n = fb - 8 - 4 * d - 4 := by
  subst h; omega

set_option linter.unusedSectionVars false

variable [XHost] (T : TierI)

theorem pd_np_upd (a : IArgs T RfA) (g : NG T) (σ1 : RState) (x1 : KImg T.V) (φ1 : Nat) (rt1 : BitVec 64)
    (ps : List Handle) :
    ConLecheX86.F2.Prove.F11.Tbl.RecFire.NG.np T a { g with σ := σ1, x := x1, φ := φ1, rt := rt1, ps := ps } = ConLecheX86.F2.Prove.F11.Tbl.RecFire.NG.np T a g := rfl

theorem pd_fb_upd (a : IArgs T RfA) (g : NG T) (σ1 : RState) (x1 : KImg T.V) (φ1 : Nat) (rt1 : BitVec 64)
    (ps : List Handle) :
    ConLecheX86.F2.Prove.F11.Tbl.RecFire.NG.fb T a { g with σ := σ1, x := x1, φ := φ1, rt := rt1, ps := ps } = ConLecheX86.F2.Prove.F11.Tbl.RecFire.NG.fb T a g := rfl

theorem pd_D2_upd (a : IArgs T RfA) (g : NG T) (σ1 : RState) (x1 : KImg T.V) (φ1 : Nat) (rt1 : BitVec 64)
    (v : Handle) :
    ConLecheX86.F2.Prove.F11.Tbl.RecFire.NG.D2 T a { g with σ := σ1, x := x1, φ := φ1, rt := rt1, ps := g.ps ++ [v] } =
      ConLecheX86.F2.Prove.F11.Tbl.RecFire.NG.D2 T a g ++ [BitVec.ofNat 32 v] := by
  simp only [ConLecheX86.F2.Prove.F11.Tbl.RecFire.NG.D2, ConLecheX86.F2.Prove.F11.Tbl.RecFire.NG.D1, ConLecheX86.F2.Prove.F11.Tbl.RecFire.NG.np, u32s, List.map_append, List.map_cons, List.map_nil, List.append_assoc,
    List.cons_append]

set_option maxHeartbeats 8000000 in
theorem pin_br2 {k : Nat} (hk : XInfixAt code k) (nd : Nat)
    (hdv : (dropVarsIC T nd).Meets 0 (Kraken.Labels.label! "ib_drop_vars"))
    (a : IArgs T RfA) (R : SepProp) (ra : Int64) (t : MachineData) (g : NG T) (hgj : g.ps.length ≠ g.np T a) :
    (cuts T nd a R ra t).Region ((recFireC T nd).Outcome 0 a R ra t) (.pin g) := by
  xenter hk
  obtain ⟨hB0, hN, hrun, hpl, hr12, hrbx, hbuf, hnp0⟩ := hpre
  obtain ⟨htsp, h14, h15, hdf, hkept, hS, hB, ⟨s0, hs0, hargs, hacc⟩, hal⟩ := id hB0
  obtain ⟨-, -, ⟨-, -, ⟨e, -, -, -, hmi, -, -⟩, -⟩, -, hφt, hlim, hneed, hroom0⟩ := id hargs
  obtain ⟨-, hra, -, harea⟩ := id hacc
  rw [hs0] at hneed harea
  have hneed' : a.lo.toNat + (80 + nd) ≤ t.regs.rsp.toBitVec.toNat := hneed
  have hs72 : s.regs.rsp.toBitVec.toNat + 72 = t.regs.rsp.toBitVec.toNat := by
    have h1 : t.regs.rsp.toBitVec.toNat = (s.regs.rsp.toBitVec.toNat + 72) % 2 ^ 64 := by
      rw [htsp, BitVec.toNat_add]; rfl
    have := s.regs.rsp.toBitVec.isLt
    omega
  have hts : t.regs.rsp.toBitVec - 72#64 = s.regs.rsp.toBitVec := by rw [htsp]; exact BitVec.add_sub_cancel _ _
  obtain ⟨hsr, hsw⟩ := harea.guard (slack := 72) (by omega)
  rw [hts] at hsr hsw
  have harea' : StackArea a.lo (s.regs.rsp.toBitVec - 8#64) := by
    have := harea.below (n := 80) (by omega)
    rwa [show t.regs.rsp.toBitVec - BitVec.ofNat 64 80 = s.regs.rsp.toBitVec - 8#64 by rw [htsp]; bv_omega] at this
  have hmi32 : a.a.rc.mI < 2 ^ 32 := by
    have h := hmi
    unfold RsMI at h
    rw [← h]; exact (lo32 e 1).isLt
  have e14 : s.regs.r14.toBitVec = a.S := by rw [h14]; exact hS
  have e15 : s.regs.r15.toBitVec = a.B := by rw [h15]; exact hB
  have hw944 : WrOK (s.regs.r14.toBitVec + 944#64) 8 := by rw [e14]; exact hra.2.1
  have hlt : g.ps.length < g.np T a := Nat.lt_of_le_of_ne hpl hgj
  have hnp32 : g.np T a < 2 ^ 32 := by
    obtain ⟨-, -, -, -, -, -, -, -, ha32, -⟩ := id hN
    show g.args.length - nIOf T a < 2 ^ 32; omega
  have hnz0 : BitVec.ofNat 64 (ConLecheX86.F2.Prove.F11.Tbl.RecFire.NG.np T a g - g.ps.length) ≠ 0#64 := by
    intro h0
    have h1 := congrArg BitVec.toNat h0
    simp only [BitVec.toNat_ofNat] at h1
    omega
  have hpack := And.intro hN (And.intro hrun (And.intro hB0 hargs))
  clear hN hrun hB0 hargs hmi
  delta Saved Rest Loc3
  simp only [IbRoom, IbList]
  rw [← e14]
  xrunH hk
  all_goals first
    | (exact absurd ‹BitVec.ofNat 64 (ConLecheX86.F2.Prove.F11.Tbl.RecFire.NG.np T a g - g.ps.length) = 0#64› hnz0)
    | refine ?neb
  case neb =>
    obtain ⟨hN, hrun, hB0, hargs⟩ := hpack
    obtain ⟨⟨hrep, hgeo, hka, hext, hφ, hext_pk, hrt, hroom⟩, hx1, hx2, hgaa, hldom, hvls, hlargs, hlps, ha32, hl32, hfr1,
      hfr8, hfrl, hfrt⟩ := id hN
    have hjA : g.ps.length < g.args.length := by
      have : g.np T a ≤ g.args.length := Nat.sub_le _ _
      omega
    have hj : g.ps.length < (u32s g.args).length := by simp only [u32s, List.length_map]; exact hjA
    have hjT : g.ps.length < (g.args.take (g.np T a)).length := by
      simp only [List.length_take]; omega
    have hrl := a.rl.isLt
    have hD2 : (g.D2 T a).length = g.lvls.length + g.lvls.length % 2 + 1 + g.ps.length := by
      simp only [ConLecheX86.F2.Prove.F11.Tbl.RecFire.NG.D2, ConLecheX86.F2.Prove.F11.Tbl.RecFire.NG.D1, pad1, u32s, List.length_append, List.length_map, List.length_replicate,
        List.length_cons]; omega
    have hfb : g.fb T a = 8 * ((g.lvls.length + g.lvls.length % 2 + 1 + g.np T a + 3) / 2) := pin_fb _ _
    have hsz : 4 ≤ g.fb T a - 8 - 4 * (g.D2 T a).length := by omega
    have hr12n : s.regs.r12.toBitVec.toNat = g.fr.toNat + 8 + 4 * (g.D2 T a).length := by
      rw [hr12, BitVec.toNat_add, BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat]; omega
    have hr8 : 4 * g.args.length ≤ round8 (4 * g.args.length) := by unfold round8; omega
    have hbufn : (g.fr + BitVec.ofNat 64 (g.fb T a)).toNat = g.fr.toNat + g.fb T a := by
      rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
    have hrtl := hroom.le2
    have hrbxn : s.regs.rbx.toBitVec.toNat = g.fr.toNat + g.fb T a + 4 * g.ps.length := by
      rw [hrbx, BitVec.toNat_add, hbufn, BitVec.toNat_ofNat]
      rw [hbufn] at hbuf
      omega
    have hrdb : RdOK s.regs.rbx.toBitVec 4 := by
      refine RdOK.within_wr hra.2.2.2 ?_
      have := a.rt.isLt
      rw [hbufn] at hbuf
      simp only [BitVec.toNat_sub]
      omega
    have hwr12 : WrOK s.regs.r12.toBitVec 4 := by
      refine hra.2.2.2.within ?_
      have := a.rt.isLt
      simp only [BitVec.toNat_sub]
      omega
    have hlive : LiveE g.σ.store g.args[g.ps.length] := (hlargs _ (List.getElem_mem hjA)).ext hx2
    have hh32 : g.args[g.ps.length] < 2 ^ 32 := ConLecheX86.F2.Prove.F7.LiveE.lt32 hrep.1.wf2 hlive
    rw [WordList.words32_cell (g.fr + BitVec.ofNat 64 (g.fb T a)) (u32s g.args) g.ps.length hj, ← hrbx,
      pd_cut4 s.regs.r12.toBitVec (g.fb T a - 8 - 4 * (g.D2 T a).length) hsz (by omega)]
    have hpack2 := And.intro hN (And.intro hrun (And.intro hB0 (And.intro hargs (And.intro hgaa hvls))))
    clear hN hrun hB0 hargs hgaa hvls
    xrun hk
    xcallI hdv with (⟨a.S, a.B, a.fe, g.x, g.σ, g.φ, a.lo, a.lim, a.rb, g.rt, a.rl,
        ⟨nIOf T a, g.args[g.ps.length]⟩⟩ : IArgs T NE) (frame := F1)
    case hmem =>
      rw [e14]
      delta IAt
      simp only [IbRoom]
      try dsimp only
      xent
    case h14 => exact e14
    case h15 => exact e15
    case hregs =>
      refine ⟨?_, ?_, hlive⟩
      · show (BitVec.ofNat 64 (nIOf T a)).toNat = nIOf T a
        rw [BitVec.toNat_ofNat]; apply Nat.mod_eq_of_lt; show a.a.rc.mI - a.a.rc.rP < 2 ^ 64; omega
      · have e1 : ((u32s g.args).getD g.ps.length 0#32).toNat = g.args[g.ps.length] := by
          rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj, Option.getD_some]
          simp only [u32s, List.getElem_map, BitVec.toNat_ofNat]
          exact Nat.mod_eq_of_lt hh32
        first
          | (show (BitVec.setWidth 64 ((u32s g.args).getD g.ps.length 0#32)).toNat = g.args[g.ps.length]
             rw [BitVec.toNat_setWidth, e1]; exact Nat.mod_eq_of_lt (by omega))
          | (simp only [F7.callEntry_rsi, BitVec.toNat_setWidth, e1]; omega)
    case hrep => exact hrep
    case htop => exact Nat.le_trans hφ hφt
    case hlo => exact hlim
    case hneed => show a.lo.toNat + nd + 8 ≤ s.regs.rsp.toBitVec.toNat; omega
    case hroom => exact hroom
    case hacc => exact hka
    case hracc => exact pin_racc_mono hra hrt hroom.le2
    case hxacc => trivial
    case harea => exact harea'
    case hal => show s.regs.rsp.toBitVec.toNat % 16 = 0; omega
    case hdf => first | rfl | exact hdf
    case hend =>
      intro ra' a' s' hg' hm'
      refine Runs.done (Or.inl (ConLecheX86.F2.Prove.F11.ibC.out_end_of T hg' ?_ ?_ hkept ?_))
      · rw [F7.callEntry_r14]; exact h14
      · rw [F7.callEntry_r15]; exact h15
      · (have h0 := hm'; repeat (first | with_reducible exact h0 | replace h0 := any_absorb h0))
    case hret =>
      intro s1 v σ1 x1 φ1 rt1 hM1 hres1 hrep1 hgeo1 hka1 hext1 hφ1 hext1_pk hrt1 hroom1
      dsimp only at hM1 hres1 hrep1 hgeo1 hka1 hext1 hφ1 hext1_pk hrt1 hroom1
      have hrax1 : s1.regs.rax.toBitVec.toNat = v := hres1.1
      have hlv1 : LiveE σ1.store v := hres1.2
      have hv32 : BitVec.setWidth 32 s1.regs.rax.toBitVec = BitVec.ofNat 32 v := by
        apply BitVec.eq_of_toNat_eq
        rw [BitVec.toNat_setWidth, BitVec.toNat_ofNat, hrax1]
      have hpM := And.intro hM1 hrax1
      clear hM1 hres1
      delta IAt
      try dsimp only
      xrun hk
      xcut (.pin { g with σ := σ1, x := x1, φ := φ1, rt := rt1, ps := g.ps ++ [v] })
      case pre =>
        obtain ⟨hN, hrun, hB0, hargs, hgaa, hvls⟩ := hpack2
        refine ⟨⟨htsp, h14, h15, (by first | rfl | exact hdf), hkept, hS, hB, ⟨s0, hs0, hargs, hacc⟩, hal⟩,
          ⟨⟨hrep1, ConLecheX86.F2.Prove.F11.IGeom.trans T hgeo hgeo1, hka1, ConLecheX86.Model.Store.Ext.trans hext hext1, Nat.le_trans hφ1 hφ, (ConLecheX86.F2.Prove.F7.KPadsKept.trans hext hext1 hext_pk hext1_pk),
            Nat.le_trans hrt hrt1, hroom1⟩, hx1, ConLecheX86.Model.Store.Ext.trans hx2 hext1, hgaa, hldom, hvls, hlargs, ?_, ha32, hl32,
            hfr1, hfr8, hfrl, Nat.le_trans hfrt hrt1⟩,
          DoneP.step hrun hjT (by rw [List.getElem_take]; exact hpM.1), ?_, ?_, ?_, Nat.le_trans hbuf hrt1, hnp0⟩
        · intro h hh
          rcases List.mem_append.1 hh with hh | hh
          · exact (hlps h hh).ext hext1
          · rw [List.mem_singleton.1 hh]; exact hlv1
        · show (g.ps ++ [v]).length ≤ g.np T a
          simp only [List.length_append, List.length_singleton, List.length_cons, List.length_nil, Nat.zero_add]; omega
        · first
            | (rw [pd_D2_upd T a g σ1 x1 φ1 rt1 v]
               apply BitVec.eq_of_toNat_eq
               simp only [BitVec.toNat_add, BitVec.toNat_ofNat, List.length_append, List.length_cons,
                 List.length_nil]
               omega)
            | (apply BitVec.eq_of_toNat_eq
               simp only [ConLecheX86.F2.Prove.F11.Tbl.RecFire.NG.D2, ConLecheX86.F2.Prove.F11.Tbl.RecFire.NG.D1, ConLecheX86.F2.Prove.F11.Tbl.RecFire.NG.np, u32s, pad1, List.length_append, List.length_cons, List.length_map,
                 List.length_replicate, List.length_nil, BitVec.toNat_add, BitVec.toNat_ofNat]
               omega)
        · first
            | ((try simp only [pd_fb_upd])
               apply BitVec.eq_of_toNat_eq
               simp only [afterCall, BitVec.toNat_add, BitVec.toNat_ofNat, List.length_append, List.length_singleton,
                 List.length_cons, List.length_nil, Nat.zero_add]
               omega)
      case mem =>
        have hbe : (g.fr + BitVec.ofNat 64 (g.fb T a) + BitVec.ofNat 64 (round8 (4 * g.args.length))).toNat =
            (g.fr + BitVec.ofNat 64 (g.fb T a)).toNat + round8 (4 * g.args.length) := by
          rw [BitVec.toNat_add, BitVec.toNat_ofNat]
          have := g.rt.isLt
          omega
        first
          | rw [hv32] at hm
          | simp only [hv32] at hm
          | skip
        rw [pd_sub1 (n := g.np T a - g.ps.length) (by omega) (by omega)] at hm
        delta Saved Rest Loc3
        simp only [IbList]
        try dsimp only
        try rw [pd_D2_upd T a g σ1 x1 φ1 rt1 v]
        try rw [pd_np_upd T a g σ1 x1 φ1 rt1 (g.ps ++ [v])]
        try rw [pd_fb_upd T a g σ1 x1 φ1 rt1 (g.ps ++ [v])]
        rw [WordList.words32_append, X86WP.Heap.pointsToWords32_cons, X86WP.Heap.pointsToWords32_nil, sepConj_emp,
          ← hr12, WordList.words32_cell (g.fr + BitVec.ofNat 64 (g.fb T a)) (u32s g.args) g.ps.length hj, ← hrbx,
          ← pin_join (a := g.fr + BitVec.ofNat 64 (g.fb T a) + BitVec.ofNat 64 (round8 (4 * g.args.length)))
            (b := g.rt) (c := rt1.toNat) hbe hbuf hrt1 (Nat.le_of_lt rt1.isLt)]
        simp only [List.length_append, List.length_singleton, List.length_cons, List.length_nil, Nat.zero_add]
        rw [show g.np T a - (g.ps.length + 1) = g.np T a - g.ps.length - 1 by omega]
        rw [pd_sz4 (g.fb T a) (g.D2 T a).length _
          (by simp only [ConLecheX86.F2.Prove.F11.Tbl.RecFire.NG.D2, ConLecheX86.F2.Prove.F11.Tbl.RecFire.NG.D1, u32s, pad1, List.length_append, List.length_map, List.length_replicate,
                List.length_cons] <;> omega)]
        xsep hm
      case meas =>
        show g.np T a - (g.ps ++ [v]).length + 2 < g.np T a - g.ps.length + 2
        simp only [List.length_append, List.length_singleton, List.length_cons, List.length_nil, Nat.zero_add]
        omega

end ConLecheX86.F2.Prove.F11.Tbl.RecFire
