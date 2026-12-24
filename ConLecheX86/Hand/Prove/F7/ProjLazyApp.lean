import ConLecheX86.Hand.Prove.F7.ProjLazyAppBase
import ConLecheX86.Prove.F7.ReduceNatBinEntry

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open Kraken.X64.Parser
open ConLecheX86.Model ConLecheX86.Prove.Store
open_if_ns ConLecheX86.Prove.Env
open_if_ns ConLecheX86.F2.Prove.Store ConLecheX86.F2.Prove.Env

namespace ConLecheX86.Hand.Prove.F7.ProjLazy
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F7
open_if_ns ConLecheX86.F2.Prove.F7

open ConLecheX86.Hand.Model.ProjLazy

noncomputable section

section Region

variable (W : ConLecheX86.F2.Prove.F7.KView) [XHost] (K : EnvV → Nat → Bool → KnotH) (L : Lim2)

open ConLecheX86.F2.Prove.F7.SpineWalk in
/-- The loop of `spine_len` inline at `proj_lazy__app`, with its end label, inside `codePL`. -/
theorem app_walk_at {k : Nat} (hk : XInfixAt codePL k) :
    ∃ k', XInfixAt (walkK "proj_lazy__app_sl" "proj_lazy__app_sl_one" "proj_lazy__app_k" .r12) k' := by
  have e : codePL = (p0 ++ p0p ++ p1o ++ p1) ++ (walkCode "proj_lazy__app_sl" "proj_lazy__app_sl_one" .r12 ++
      (endCode "proj_lazy__app_k" ++ p1k.tail)) ++ (p2 ++ p3 ++ p3k ++ p3c ++ p4 ++ p4l ++ p5 ++ p5l ++ p6 ++ p7 ++ p7o ++ p7f ++ p7k ++ p8 ++
      p8w ++ p8x ++ p8o ++ p9 ++ p9k ++ p10 ++ p11 ++ p12 ++ p13 ++ p13l) := by
    simp only [codePL, List.append_assoc]; rfl
  rw [e] at hk
  exact ⟨_, walkK_of hk.append_left.append_right⟩

open ConLecheX86.F2.Prove.F7.SpineWalk in
/-- The loop's odd exit `proj_lazy__app_sl_one` inside `codePL`. -/
theorem app_one_at {k : Nat} (hk : XInfixAt codePL k) :
    ∃ k', XInfixAt (oneCode "proj_lazy__app_sl_one" "proj_lazy__app_k" .r12) k' := by
  have e : codePL = (p0 ++ p0p) ++ oneCode "proj_lazy__app_sl_one" "proj_lazy__app_k" .r12 ++ (p1 ++ p1w ++ p1k ++ p2 ++ p3 ++
      p3k ++ p3c ++ p4 ++ p4l ++ p5 ++ p5l ++ p6 ++ p7 ++ p7o ++ p7f ++ p7k ++ p8 ++ p8w ++ p8x ++ p8o ++ p9 ++ p9k ++ p10 ++ p11 ++ p12 ++ p13 ++ p13l) := by
    simp only [codePL, List.append_assoc]; rfl
  rw [e] at hk
  exact ⟨_, hk.append_left.append_right⟩

set_option maxHeartbeats 40000000 in
/-- **The region of `proj_lazy__app`**: `spine_len`, the head's tag, the count tests, and at two arguments the
level-list and flag tests; every run reaches `proj_lazy__k1`, `proj_lazy__def`, `proj_lazy__none` or a give-up of
the callee. -/
theorem r_app {k : Nat} (hk : XInfixAt codePL k) (npl f : Nat) (x : KArgs (ConLecheX86.F2.Prove.F7.KView.withEnv W) PL) (R : SepProp) (ra : Int64) (t : MachineData)
    (hSL : ConLecheX86.F2.Prove.F5.Spine.spineLenC2.Meets 0 (Kraken.Labels.label! "spine_len"))
    (hRn : ConLecheX86.F2.Prove.F7.ReduceNat.RnView (ConLecheX86.F2.Prove.F7.KView.withEnv W))
    (x1 : KImg (ConLecheX86.F2.Prove.F7.KView.withEnv W)) (φ1 : Nat) :
    (cuts W K L npl f x R ra t).Region ((plC W K L npl f).Outcome 0 x R ra t) (.app x1 φ1) := by
  xenter hk
  obtain ⟨hbase, ⟨f1, a1, hvpe⟩, htie⟩ := hpre
  have hbase0 := hbase
  obtain ⟨hsp, hdf, hkept, h14, h15, hbx, hal, hlimt, hargs, hacc, hrep, hgeo, hext, hφ1, hpk⟩ := hbase0
  try dsimp only at hrep hgeo hext hφ1 hpk
  have hargs0 := hargs
  have hacc00 := hacc
  obtain ⟨h14t, h15t, ⟨hdiT, hsiT, hdxT, hcxT, hsnT, hlive, -⟩, -, hφn, hφt, hlo, hneed⟩ := hargs0
  obtain ⟨hacc0, -, harea⟩ := hacc00
  replace hacc0 := ConLecheX86.F2.Prove.F7.KAcc.of_geom hacc0 hgeo
  have hacc1 := hacc0
  obtain ⟨hsA, htA, heA, hhA, hkA⟩ := hacc1
  have hok := hrep.1
  have hS : s.regs.r14.toBitVec = x.S := by rw [h14]; exact h14t
  have hB : s.regs.r15.toBitVec = x.B := by rw [h15]; exact h15t
  have hsl : cStackSlack = 331776 := rfl
  have htN : s.regs.rsp.toBitVec.toNat + 72 = t.regs.rsp.toBitVec.toNat := by
    have h1 := congrArg BitVec.toNat hsp
    rw [BitVec.toNat_add] at h1
    have h2 := s.regs.rsp.toBitVec.isLt
    simp only [BitVec.toNat_ofNat] at h1
    lia
  have hal0 : s.regs.rsp.toBitVec.toNat % 16 = 0 := by lia
  have hlo8 : x.lo.toNat + 8 ≤ s.regs.rsp.toBitVec.toNat := by lia
  have hareaC : StackArea x.lo (s.regs.rsp.toBitVec - 8#64) := by
    have h1 := harea.below (n := 80) (by show x.lo.toNat + 80 ≤ t.regs.rsp.toBitVec.toNat; lia)
    have e : t.noMem.regs.rsp.toBitVec - BitVec.ofNat 64 80 = s.regs.rsp.toBitVec - 8#64 := by
      show t.regs.rsp.toBitVec - BitVec.ofNat 64 80 = _
      rw [← hsp]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
    rw [e] at h1; exact h1
  have hpe32 : x.a.pe < 2 ^ 32 := ConLecheX86.F2.Prove.F7.LiveE.lt32 hok.wf2 hlive
  xrun hk stops ["proj_lazy__app_sl"]
  obtain ⟨kw, hkw⟩ := app_walk_at hk
  obtain ⟨kw1, hkw1⟩ := app_one_at hk
  refine ConLecheX86.F2.Prove.F7.SpineWalk.walk_knot (ConLecheX86.F2.Prove.F7.KView.withEnv W) hkw hkw1
    (Or.inr (Or.inr (Or.inl rfl))) x x1 x.σ φ1 emp (Fr ra t s.regs.rsp.toBitVec none ∗ R) _ x.a.pe _ _ ?_ ?_ ?_ ?_
    ⟨f1, a1, hvpe⟩ hrep hacc0 ?_
  · simp only [Mem, ConLecheX86.F2.Prove.F7.KAt]
    xent
  · exact hB
  · exact ConLecheX86.Prove.F7.UnfoldDef.zext32 hbx hpe32
  · first | rfl | simp [Reg64s.get64]
  · intro fl vh vk kk hd hnum hfn hviewhd hrdx hrax m hm
    obtain ⟨vhd, hvhd⟩ := Option.isSome_iff_exists.mp hviewhd
    obtain ⟨htag, hfl, h2h, hend, hw32⟩ := ConLecheX86.Prove.Store.live_facts2 hok hvhd
    have hup := Node.units_pos (Node.e vhd)
    have hB' : RdOK s.regs.r15.toBitVec (4 * x1.img.us.length) := by rw [hB]; exact hsA.2.1
    have hrax' : vk.toNat = kk := hrax
    have hrdx' : vh.toNat = hd := hrdx
    have hdi' : vh.toNat < x1.img.us.length := by lia
    xgoto hk hm
    simp only [ConLecheX86.F2.Prove.F7.KAt, Fr, Slot, ConLecheX86.F2.Prove.F7.KCells, KnotWords,
      ConLecheX86.Prove.F7.LimitCell, ConLecheX86.Prove.F7.FuelCell, ConLecheX86.Prove.F7.TowerCell,
      ConLecheX86.Prove.Store.StoreCells2]
    rw [← hS, ← hB]
    have hbpv : (BitVec.setWidth 64 (BitVec.setWidth 32 vh)).toNat = hd :=
      ConLecheX86.Prove.F7.UnfoldDef.zext32 hrdx' hw32
    have hkkpe : kk ≤ x.a.pe := by
      have := ConLecheX86.Hand.Prove.F7.ProjLazy.UW.numArgsS_le2 (x.a.pe + 1) (Nat.lt_succ_self _) hnum; lia
    have hbaseN : ∀ s2 : MachineData, s2.regs.rsp = s.regs.rsp → s2.df = false → s2.regs.r14 = s.regs.r14 →
        s2.regs.r15 = s.regs.r15 → s2.regs.rbx = s.regs.rbx → Base W K L npl f x t ⟨x1, x.σ, φ1⟩ s2 := by
      intro s2 e1 e2 e3 e4 e5
      refine ⟨?_, e2, hkept, ?_, ?_, ?_, hal, hlimt, hargs, hacc, hrep, hgeo, hext, hφ1, hpk⟩
      · rw [e1]; exact hsp
      · rw [e3]; exact h14
      · rw [e4]; exact h15
      · rw [e5]; exact hbx
    xstep 8
    ·
      rename_i hne
      rw [hbpv] at hne
      have hnc : ∀ c us, vhd ≠ .const c us := by
        intro c us hc
        have h4 := ConLecheX86.F2.Prove.F7.ReduceNat.tag8_ne hok.arena hvhd hne
        rw [hc] at h4
        exact h4 rfl
      xcut (.none_ ⟨x1, x.σ, φ1⟩)
      · exact ⟨hbaseN _ rfl hdf rfl rfl rfl, Tie.pure W K L (v := none) (σ := x.σ) (Tie.of_eq W K L htie (by
          rw [ap_app_run hnum hfn, ap_at_notconst hvhd hnc]; rfl))⟩
      · simp only [Mem, Fr, Slot, ConLecheX86.F2.Prove.F7.KCells, KnotWords,
          ConLecheX86.Prove.F7.LimitCell, ConLecheX86.Prove.F7.FuelCell, ConLecheX86.Prove.F7.TowerCell,
          ConLecheX86.Prove.Store.StoreCells2]
        rw [← hS, ← hB]
        refine SepProp.Satisfies.mono ?_ hm
        xent
    ·
      rename_i ht4 hr1
      rw [hbpv] at ht4
      obtain ⟨c, us, rfl⟩ := (ConLecheX86.Prove.F7.ReduceNat.tag_const_iff vhd).mp
        (ConLecheX86.F2.Prove.F7.ReduceNat.tag8_eq hok.arena hvhd ht4)
      have hk1 : kk = 1 := by rw [← hrax', hr1]; rfl
      subst hk1
      xcut (.k1 x1 φ1 hd c us)
      · refine ⟨hbaseN _ rfl hdf rfl rfl rfl, ⟨hbpv, hrax', hvhd, hfn, hnum⟩, Tie.of_eq W K L htie ?_⟩
        rw [ap_app_run hnum hfn, ap_at_const hvhd, ConLecheX86.Prove.F7.RM.bind_ok (ap_lnil x.σ us),
          ite_eq_right (by lia)]
        by_cases hb : (x.σ.store.viewLs? us == some []) = true ∧
            (M3c.wkIs x.fe c .natSuccName = true ∨ M3c.wkIs x.fe c .byteArraySizeName = true)
        · rw [ite_eq_left ⟨rfl, hb⟩, ite_eq_left hb]; rfl
        · rw [ite_eq_right (fun h => hb h.2), ite_eq_right hb]
      · simp only [Mem, Fr, Slot, ConLecheX86.F2.Prove.F7.KCells, KnotWords,
          ConLecheX86.Prove.F7.LimitCell, ConLecheX86.Prove.F7.FuelCell, ConLecheX86.Prove.F7.TowerCell,
          ConLecheX86.Prove.Store.StoreCells2]
        rw [← hS, ← hB]
        refine SepProp.Satisfies.mono ?_ hm
        xent
    ·
      rename_i ht4 hr1 hr2
      rw [hbpv] at ht4
      obtain ⟨c, us, rfl⟩ := (ConLecheX86.Prove.F7.ReduceNat.tag_const_iff vhd).mp
        (ConLecheX86.F2.Prove.F7.ReduceNat.tag8_eq hok.arena hvhd ht4)
      have hk1 : kk ≠ 1 := by
        intro he; rw [← hrax'] at he
        have : vk = 1#64 := BitVec.eq_of_toNat_eq (by rw [he]; rfl)
        rw [this] at hr1; exact absurd hr1 (by decide)
      have hk2 : kk ≠ 2 := by
        intro he; rw [← hrax'] at he
        have : vk = 2#64 := BitVec.eq_of_toNat_eq (by rw [he]; rfl)
        rw [this] at hr2; exact absurd hr2 (by decide)
      xcut (.dfn x1 φ1 hd c us kk)
      · refine ⟨hbaseN _ rfl hdf rfl rfl rfl, ⟨hbpv, hrax', hvhd, hfn, hnum⟩, Tie.of_eq W K L htie ?_⟩
        rw [ap_app_run hnum hfn, ap_at_const hvhd, ite_eq_right (by lia), ite_eq_right (by lia)]
      · simp only [Mem, Fr, Slot, ConLecheX86.F2.Prove.F7.KCells, KnotWords,
          ConLecheX86.Prove.F7.LimitCell, ConLecheX86.Prove.F7.FuelCell, ConLecheX86.Prove.F7.TowerCell,
          ConLecheX86.Prove.Store.StoreCells2]
        rw [← hS, ← hB]
        refine SepProp.Satisfies.mono ?_ hm
        xent
      · lia
    ·
      rename_i ht4 hr1 hr2
      rw [hbpv] at ht4
      obtain ⟨c, us, rfl⟩ := (ConLecheX86.Prove.F7.ReduceNat.tag_const_iff vhd).mp
        (ConLecheX86.F2.Prove.F7.ReduceNat.tag8_eq hok.arena hvhd ht4)
      have hk2 : kk = 2 := by rw [← hrax', hr2]; rfl
      subst hk2
      obtain ⟨⟨nv, hnd⟩, ⟨lus, hlus⟩, hc32, hus32, hpk2⟩ :=
        ConLecheX86.Hand.Prove.F7.ProjLazy.UW.viewE_const2 hok hvhd
      have hu8 : (Node.e (NodeE.const c us)).units = 8 := by simp [Node.units, Node.small, Node.words]
      rw [hu8] at hend
      have hbp8 : (BitVec.setWidth 64 (BitVec.setWidth 32 vh)).toNat + 8 ≤
          x1.img.us.length := by lia
      have hu23 := ConLecheX86.Prove.Store.u64At_pack hpk2 hc32 hus32
      xstep 1
      have hrdx2 : (BitVec.setWidth 64 (x1.img.us.getD ((BitVec.setWidth 64 (BitVec.setWidth 32
          vh)).toNat + 3) 0#32)).toNat = us := by
        rw [hbpv]; exact ConLecheX86.Prove.Store.unit_val hu23.2 hus32
      generalize BitVec.setWidth 64 (x1.img.us.getD ((BitVec.setWidth 64 (BitVec.setWidth 32
          vh)).toNat + 3) 0#32) = rU at hrdx2 ⊢
      obtain ⟨-, hus4, -, -, -⟩ := ConLecheX86.F2.Prove.F7.ReduceNat.ls_facts hok hlus
      have hrU4 : rU.toNat + 4 ≤ x1.img.us.length := by lia
      xstep
      ·
        rename_i hz0
        have hlsne : lus ≠ [] := ConLecheX86.F2.Prove.F7.ReduceNat.ls_ne_nil_of_nz hok hlus hrdx2 hz0
        clear hz0
        have hb : (x.σ.store.viewLs? us == some []) = false := by rw [hlus]; simpa using hlsne
        xrun hk
        xcut (.dfn x1 φ1 hd c us 2)
        · refine ⟨hbaseN _ rfl hdf rfl rfl rfl, ⟨hbpv, hrax', hvhd, hfn, hnum⟩, Tie.of_eq W K L htie ?_⟩
          rw [ap_app_run hnum hfn, ap_at_const hvhd, ite_eq_right (by simp [hb]), ite_eq_right (by lia)]
        · simp only [Mem, Fr, Slot, ConLecheX86.F2.Prove.F7.KCells, KnotWords,
            ConLecheX86.Prove.F7.LimitCell, ConLecheX86.Prove.F7.FuelCell, ConLecheX86.Prove.F7.TowerCell,
            ConLecheX86.Prove.Store.StoreCells2]
          rw [← hS, ← hB]
          refine SepProp.Satisfies.mono ?_ hm
          xent
      ·
        rename_i hz0
        have hnil : lus = [] := ConLecheX86.F2.Prove.F7.ReduceNat.ls_nil_of_zero hok hlus hrdx2 hz0
        clear hz0
        subst hnil
        have hb : (x.σ.store.viewLs? us == some []) = true := by rw [hlus]; rfl
        have hrN : (BitVec.setWidth 64 (x1.img.us.getD ((BitVec.setWidth 64 (BitVec.setWidth 32
            vh)).toNat + 2) 0#32)).toNat = c := by
          rw [hbpv]; exact ConLecheX86.Prove.Store.unit_val hu23.1 hc32
        obtain ⟨-, hc6, -⟩ := ConLecheX86.F2.Prove.F7.ReduceNat.name_facts hok hnd
        have hF := hRn x.fe x1 x.σ hrep
        have hF32 := @id ((u64At x1.img.us (c + 4) >>> 32).toNat % 32 < 32) (Nat.mod_lt _ (by decide))
        xrun hk
        ·
          rename_i _ hjbe
          simp only [ConLecheX86.F2.Prove.F7.ReduceNat.flag_val] at hjbe
          rw [hrN] at hjbe
          have h8 := ConLecheX86.Prove.F7.ReduceNat.fl_le8 hF32 hjbe
          have hno : opNameH x.fe c = false :=
            ap_opName_false hF hnd (by lia)
          xcut (.dfn x1 φ1 hd c us 2)
          · refine ⟨hbaseN _ rfl hdf rfl rfl rfl, ⟨hbpv, hrax', hvhd, hfn, hnum⟩, Tie.of_eq W K L htie ?_⟩
            rw [ap_app_run hnum hfn, ap_at_const hvhd, ite_eq_right (by simp [hno]), ite_eq_right (by lia)]
          · simp only [Mem, Fr, Slot, ConLecheX86.F2.Prove.F7.KCells, KnotWords,
              ConLecheX86.Prove.F7.LimitCell, ConLecheX86.Prove.F7.FuelCell, ConLecheX86.Prove.F7.TowerCell,
              ConLecheX86.Prove.Store.StoreCells2]
            rw [← hS, ← hB]
            refine SepProp.Satisfies.mono ?_ hm
            xent
        ·
          rename_i _ hjbe hja
          simp only [ConLecheX86.F2.Prove.F7.ReduceNat.flag_val] at hjbe hja
          rw [hrN] at hjbe hja
          have h9 := ConLecheX86.Prove.F7.ReduceNat.fl_ge9 hF32 hjbe
          have h24 := ap_fl_le24 hF32 h9 hja
          have hop : opNameH x.fe c = true := (ap_opName_iff hF hnd).mpr ⟨h9, h24⟩
          xcut (.none_ ⟨x1, x.σ, φ1⟩)
          · exact ⟨hbaseN _ rfl hdf rfl rfl rfl, Tie.pure W K L (v := none) (σ := x.σ) (Tie.of_eq W K L htie (by
              rw [ap_app_run hnum hfn, ap_at_const hvhd, ite_eq_left ⟨rfl, hb, by simp [hop]⟩]; rfl))⟩
          · simp only [Mem, Fr, Slot, ConLecheX86.F2.Prove.F7.KCells, KnotWords,
              ConLecheX86.Prove.F7.LimitCell, ConLecheX86.Prove.F7.FuelCell, ConLecheX86.Prove.F7.TowerCell,
              ConLecheX86.Prove.Store.StoreCells2]
            rw [← hS, ← hB]
            refine SepProp.Satisfies.mono ?_ hm
            xent
        ·
          rename_i _ hjbe hja
          simp only [ConLecheX86.F2.Prove.F7.ReduceNat.flag_val] at hjbe hja
          rw [hrN] at hjbe hja
          have h9 := ConLecheX86.Prove.F7.ReduceNat.fl_ge9 hF32 hjbe
          have h24 := ap_fl_gt24 hF32 h9 hja
          have hno : opNameH x.fe c = false :=
            ap_opName_false hF hnd (by lia)
          xcut (.dfn x1 φ1 hd c us 2)
          · refine ⟨hbaseN _ rfl hdf rfl rfl rfl, ⟨hbpv, hrax', hvhd, hfn, hnum⟩, Tie.of_eq W K L htie ?_⟩
            rw [ap_app_run hnum hfn, ap_at_const hvhd, ite_eq_right (by simp [hno]), ite_eq_right (by lia)]
          · simp only [Mem, Fr, Slot, ConLecheX86.F2.Prove.F7.KCells, KnotWords,
              ConLecheX86.Prove.F7.LimitCell, ConLecheX86.Prove.F7.FuelCell, ConLecheX86.Prove.F7.TowerCell,
              ConLecheX86.Prove.Store.StoreCells2]
            rw [← hS, ← hB]
            refine SepProp.Satisfies.mono ?_ hm
            xent

end Region

end

end ConLecheX86.Hand.Prove.F7.ProjLazy
