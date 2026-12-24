import ConLecheX86.F2.Prove.Head.Clink

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Prove.Store
open ConLecheX86.Link.Head
open ConLecheX86.Prove.F7 (KSig KnotWords cStackSlack fuelTop LiveE)
open ConLecheX86.F2.Prove.F7

namespace ConLecheX86.F2.Prove.Head

section

variable [XHost] {L : Lim2} {W : KView} {hs : W.Stk} {K : EnvV → Nat → Bool → KnotH} {C : EnvV → Bool → KnotH → WmFns}
  {wm : WMem (KView.withEnv W)}
variable {n : Nat} {y : KArgs (KView.withEnv W) RunA} {R : SepProp} {ra : Int64} {t : MachineData} {b : BitVec 64}
  {M : Except Stop ((Handle × Bool) × RState)}

/-- A state with `r9` and `r8` written as the values they hold. -/
theorem wpS_r9_r8 {rest : Program} {Q : MachineData → Prop} {E : Int64 → MachineData → Prop} {s : MachineData} {A : DataMem → Prop} {a d : BitVec 64}
    (ha : s.regs.r9.toBitVec = a) (hd : s.regs.r8.toBitVec = d)
    (h : wpS rest Q E { s with regs := { s.regs with r9 := UInt64.ofBitVec a, r8 := UInt64.ofBitVec d } } A) : wpS rest Q E s A := by
  have e : { s with regs := { s.regs with r9 := UInt64.ofBitVec a, r8 := UInt64.ofBitVec d } } = s := by
    rw [← ha, ← hd, UInt64.ofBitVec_toBitVec, UInt64.ofBitVec_toBitVec]
  rw [e] at h; exact h

open ConLecheX86.Prove.F7.UnfoldDef (hi32_fld lo32_fld fld_lt32 lt_of_listAt idx12) in
open ConLecheX86.Hand.Prove.F7.ProjLazy.UW (zext_unit unit_hi_pack viewLs_len2 lsb_of viewE_const2) in
theorem defn_reads {x : KImg (KView.withEnv W)} {σ : RState} {nm us c : Handle} {cc : CInfoH} {o : Nat} {r9 r15 rbx : BitVec 64}
    (hacc : KAcc (KView.withEnv W) y.S y.B x) (h15 : r15 = y.B) (hrep : KRep (KView.withEnv W) y.fe x σ) (hcst : σ.store.viewE? c = some (.const nm us))
    (hcr : ConLecheX86.Prove.Env.CRecOK x.env.ews x.env.et o cc) (h9 : r9 = x.env.eb + BitVec.ofNat 64 (8 * o)) (hbx : rbx = BitVec.ofNat 64 c) :
    ∃ ob : BitVec 64, r9 = x.env.eb + ob * 8#64 ∧ ob.toNat = o ∧ RdOK r15 (4 * x.img.us.length) ∧ RdOK x.env.eb (8 * x.env.ews.length) ∧
      rbx.toNat + 3 < x.img.us.length ∧ rbx.toNat + 7 < x.img.us.length ∧ (ob * 8#64 + 12#64).toNat / 8 < x.env.ews.length ∧
      (BitVec.setWidth 64 (BitVec.setWidth 32 (x.env.ews.getD (ob.toNat + 1) 0#64 >>> 32)) * 8#64).toNat / 8 < x.env.ews.length ∧
      (BitVec.setWidth 64 (BitVec.setWidth 32 (x.env.ews.getD (ob.toNat + 1) 0#64 >>> 32))).toNat < 2 ^ 32 ∧
      RdOK (x.env.eb + BitVec.setWidth 64 (BitVec.setWidth 32 (x.env.ews.getD (ob.toNat + 1) 0#64 >>> 32)) * 8#64) 4 ∧
      (BitVec.setWidth 64 (x.img.us.getD (rbx.toNat + 3) 0#32)).toNat + 8 / 4 + 1 < x.img.us.length ∧ o + 6 ≤ x.env.ews.length ∧ x.env.eb.toNat + 8 * x.env.ews.length ≤ 2 ^ 64 := by
  have hok := hrep.1
  obtain ⟨-, -, -, hend, ht32⟩ := live_facts2 hok hcst
  obtain ⟨-, ⟨lus, hlus⟩, hn32, hus32, hpk⟩ := viewE_const2 hok hcst
  have hu8 : (Node.e (NodeE.const nm us)).units = 8 := by simp [Node.units, Node.small, Node.words]
  have hbxN : rbx.toNat = c := by
    rw [hbx, BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (Nat.lt_trans ht32 (by decide))
  have henv := @id (ConLecheX86.F2.Prove.Env.EnvRep σ.store y.fe x.img x.env) hrep.2.2.1.rep
  have hole := hcr.1
  have hetl := henv.et_le
  have hcap := henv.ews_cap
  have hgeo := henv.eb_geom.2
  have hrdE : RdOK x.env.eb (8 * x.env.ews.length) := RdOK.of_wr hacc.2.2.1.1
  obtain ⟨ob, hob9, hob⟩ : ∃ ob : BitVec 64, r9 = x.env.eb + ob * 8#64 ∧ ob.toNat = o := by
    refine ⟨BitVec.ofNat 64 o, ?_, by rw [BitVec.toNat_ofNat]; lia⟩
    rw [h9]; congr 1
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_mul, BitVec.toNat_ofNat]; lia
  have hplist : ConLecheX86.Prove.Env.ListAt x.env.ews x.env.et (fld (x.env.ews.getD (o + 1) 0) 32 32) cc.cv.lps := hcr.2.2.1
  have hple := hplist.1
  have hpv : (BitVec.setWidth 64 (BitVec.setWidth 32 (x.env.ews.getD (ob.toNat + 1) 0#64 >>> 32))).toNat = fld (x.env.ews.getD (o + 1) 0) 32 32 := by
    rw [hob]; exact hi32_fld _
  have hidxp : (BitVec.setWidth 64 (BitVec.setWidth 32 (x.env.ews.getD (ob.toNat + 1) 0#64 >>> 32)) * 8#64).toNat / 8 < x.env.ews.length := by
    rw [ConLecheX86.Prove.F5.Spine.idx0 hpv (fld_lt32 _ _)]
    exact lt_of_listAt hple hetl
  have hcxu : (BitVec.setWidth 64 (x.img.us.getD (rbx.toNat + 3) 0#32)).toNat = us := by
    rw [hbxN]; exact zext_unit (unit_hi_pack hpk hn32 hus32)
  obtain ⟨-, hlsN, hlu4⟩ := viewLs_len2 hok hlus
  refine ⟨ob, hob9, hob, by rw [h15]; exact hacc.1.2.1, hrdE, by lia, by lia, by rw [idx12 hob (by lia)]; lia, hidxp, ?_, ?_, ?_, by lia, hgeo⟩
  · rw [BitVec.toNat_setWidth, BitVec.toNat_setWidth]; lia
  · refine hrdE.within ?_
    rw [show x.env.eb + BitVec.setWidth 64 (BitVec.setWidth 32 (x.env.ews.getD (ob.toNat + 1) 0#64 >>> 32)) * 8#64 - x.env.eb
      = BitVec.setWidth 64 (BitVec.setWidth 32 (x.env.ews.getD (ob.toNat + 1) 0#64 >>> 32)) * 8#64 by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)]
    rw [BitVec.toNat_mul, BitVec.toNat_ofNat] at hidxp ⊢
    lia
  · rw [hcxu]; exact lsb_of hlsN hlu4

open ConLecheX86.Prove.F7.UnfoldDef (hi32_fld lo32_fld fld_lt32 len_eq len_ne lps_lt lt64_of_lt33) in
open ConLecheX86.Hand.Prove.F7.ProjLazy.UW (zext_unit unit_hi_pack viewLs_len2 viewLs_len_lt2 viewE_const2) in
/-- **The two numbers of levels**: what the comparison reads. -/
theorem defn_lens {x : KImg (KView.withEnv W)} {σ : RState} {nm us c : Handle} {cc : CInfoH} {o : Nat} {ob rbx : BitVec 64}
    (hrep : KRep (KView.withEnv W) y.fe x σ) (hcst : σ.store.viewE? c = some (.const nm us))
    (hcr : ConLecheX86.Prove.Env.CRecOK x.env.ews x.env.et o cc) (hob : ob.toNat = o) (hbx : rbx = BitVec.ofNat 64 c) :
    ∃ m, σ.store.lsLen? us = some m ∧ m < 2 ^ 64 ∧ cc.cv.lps.length < 2 ^ 64 ∧
      u64At x.img.us ((BitVec.setWidth 64 (x.img.us.getD (rbx.toNat + 3) 0#32)).toNat + 2) = BitVec.ofNat 64 m ∧
      (BitVec.setWidth 64 (BitVec.setWidth 32 (x.env.ews.getD (BitVec.toNat
        (BitVec.setWidth 64 (BitVec.setWidth 32 (x.env.ews.getD (ob.toNat + 1) 0#64 >>> 32)) * 8#64) / 8) 0#64))).toNat = cc.cv.lps.length := by
  have hok := hrep.1
  obtain ⟨-, -, -, -, ht32⟩ := live_facts2 hok hcst
  obtain ⟨-, ⟨lus, hlus⟩, hn32, hus32, hpk⟩ := viewE_const2 hok hcst
  have hbxN : rbx.toNat = c := by
    rw [hbx, BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (Nat.lt_trans ht32 (by decide))
  have henv := @id (ConLecheX86.F2.Prove.Env.EnvRep σ.store y.fe x.img x.env) hrep.2.2.1.rep
  have hplist : ConLecheX86.Prove.Env.ListAt x.env.ews x.env.et (fld (x.env.ews.getD (o + 1) 0) 32 32) cc.cv.lps := hcr.2.2.1
  have hpv : (BitVec.setWidth 64 (BitVec.setWidth 32 (x.env.ews.getD (ob.toNat + 1) 0#64 >>> 32))).toNat = fld (x.env.ews.getD (o + 1) 0) 32 32 := by
    rw [hob]; exact hi32_fld _
  have hcxu : (BitVec.setWidth 64 (x.img.us.getD (rbx.toNat + 3) 0#32)).toNat = us := by
    rw [hbxN]; exact zext_unit (unit_hi_pack hpk hn32 hus32)
  refine ⟨lus.length, by simp only [Store.lsLen?, hlus, Option.map_some], lt64_of_lt33 (viewLs_len_lt2 hok hlus), lps_lt hplist.1 henv.et_le henv.eb_geom.2, ?_, ?_⟩
  · rw [hcxu]; exact (viewLs_len2 hok hlus).1
  · rw [ConLecheX86.Prove.F5.Spine.idx0 hpv (fld_lt32 _ _), lo32_fld]
    exact hplist.2.1

theorem defn_len_ne {x : KImg (KView.withEnv W)} {σ : RState} {nm us c : Handle} {cc : CInfoH} {o : Nat} {ob rbx : BitVec 64}
    (hrep : KRep (KView.withEnv W) y.fe x σ) (hcst : σ.store.viewE? c = some (.const nm us))
    (hcr : ConLecheX86.Prove.Env.CRecOK x.env.ews x.env.et o cc) (hob : ob.toNat = o) (hbx : rbx = BitVec.ofNat 64 c)
    (h : (u64At x.img.us ((BitVec.setWidth 64 (x.img.us.getD (rbx.toNat + 3) 0#32)).toNat + 2) ==
      BitVec.setWidth 64 (BitVec.setWidth 32 (x.env.ews.getD (BitVec.toNat
        (BitVec.setWidth 64 (BitVec.setWidth 32 (x.env.ews.getD (ob.toNat + 1) 0#64 >>> 32)) * 8#64) / 8) 0#64))) = false) :
    ∃ m, σ.store.lsLen? us = some m ∧ m ≠ cc.cv.lps.length := by
  obtain ⟨m, h1, h2, h3, h4, h5⟩ := defn_lens hrep hcst hcr hob hbx
  exact ⟨m, h1, ConLecheX86.Prove.F7.UnfoldDef.len_ne h4 h5 h2 h3 h⟩

theorem defn_len_eq {x : KImg (KView.withEnv W)} {σ : RState} {nm us c : Handle} {cc : CInfoH} {o : Nat} {ob rbx : BitVec 64}
    (hrep : KRep (KView.withEnv W) y.fe x σ) (hcst : σ.store.viewE? c = some (.const nm us))
    (hcr : ConLecheX86.Prove.Env.CRecOK x.env.ews x.env.et o cc) (hob : ob.toNat = o) (hbx : rbx = BitVec.ofNat 64 c)
    (h : u64At x.img.us ((BitVec.setWidth 64 (x.img.us.getD (rbx.toNat + 3) 0#32)).toNat + 2) =
      BitVec.setWidth 64 (BitVec.setWidth 32 (x.env.ews.getD (BitVec.toNat
        (BitVec.setWidth 64 (BitVec.setWidth 32 (x.env.ews.getD (ob.toNat + 1) 0#64 >>> 32)) * 8#64) / 8) 0#64))) :
    σ.store.lsLen? us = some cc.cv.lps.length := by
  obtain ⟨m, h1, h2, h3, h4, h5⟩ := defn_lens hrep hcst hcr hob hbx
  rw [h1, ConLecheX86.Prove.F7.UnfoldDef.len_eq h4 h5 h2 h3 (beq_iff_eq.mpr h)]

omit [XHost] in
theorem zext_ofNat (u : BitVec 32) : BitVec.setWidth 64 u = BitVec.ofNat 64 u.toNat := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_setWidth, BitVec.toNat_ofNat]

omit [XHost] in
/-- One unfolding is taken. -/
theorem unit_taken {P : WmP} {b : BitVec 64} {s : MS} {w : HW} (h : HwOK P b .clink s w) (hu : w.u.ult 1#64 = false) :
    s.u ≠ 0 ∧ HwOK P b .clink { s with u := s.u - 1 } { w with u := w.u - 1#64 } := by
  have h1 : w.u = BitVec.ofNat 64 s.u := (h.u (by simp)).elim id fun h => absurd h.1 (by simp)
  have h2 : w.u.toNat = s.u % 2 ^ 64 := by rw [h1, BitVec.toNat_ofNat]
  simp only [BitVec.ult, BitVec.toNat_ofNat, decide_eq_false_iff_not] at hu
  have h0 : s.u ≠ 0 := by intro e; rw [e] at h2; lia
  refine ⟨h0, h.d, h.want, h.sn, h.i, h.mode, h.rk, h.sb, h.nx, h.c, fun _ => .inl ?_, h.l⟩
  show w.u - 1#64 = BitVec.ofNat 64 (s.u - 1)
  rw [h1]
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; lia

omit [XHost] in
/-- No unfolding is left: the word has been taken below 0. -/
theorem unit_none {P : WmP} {b : BitVec 64} {s : MS} {w : HW} (h : HwOK P b .clink s w) (hu : w.u.ult 1#64 = true) (hs : s.u ≤ 4096) :
    s.u = 0 ∧ HwOK P b .lim s { w with u := w.u - 1#64 } := by
  have h1 : w.u = BitVec.ofNat 64 s.u := (h.u (by simp)).elim id fun h => absurd h.1 (by simp)
  have h2 : w.u.toNat = s.u % 2 ^ 64 := by rw [h1, BitVec.toNat_ofNat]
  simp only [BitVec.ult, BitVec.toNat_ofNat, decide_eq_true_eq] at hu
  have h0 : s.u = 0 := by lia
  refine ⟨h0, h.d, h.want, h.sn, h.i, h.mode, h.rk, fun _ => h.sb (by simp), fun _ => h.nx (by simp),
    fun _ => (h.c (by simp)).elim .inl fun h => absurd h.1 (by simp [Lab.looseC]), fun _ => .inr ⟨rfl, h0, ?_⟩, fun h => absurd h (by simp)⟩
  show w.u - 1#64 = -1#64
  rw [h1, h0]; rfl

set_option maxHeartbeats 4000000 in
theorem r_dd {k : Nat} (hk : XInfixAt codeD k) (hK : StepKeeps L (runP K C n y)) (hF : StepFalls L (runP K C n y)) {post : MachineState → Prop} {n₀ : Nat}
    (hW : ValT9 W) {l : Lab} {g : G W} {q₀ : MachineData} (h : Facts L hs K C wm n y t b M l g q₀) (hm : wmMeas g.σ.store g.φ l g.s ≤ n₀ + 1) (g' : G W) (us : Handle)
    (cv : CValH) (x : Handle) (hint : ConLeche.ReducibilityHint) :
    (dcuts L K C wm n y R ra t b l g).Region ((cuts L hs K C wm n y R ra t b M).Tgt post n₀) (.d g' us cv x hint) := by
  xenter hk
  obtain ⟨hmid, hlx, ⟨o, h9, h8, hcr⟩, hu, nm, hcst⟩ := hpre
  have hbp := hmid.rbp
  subst hbp
  have h15 : s.regs.r15.toBitVec = y.B := by rw [hmid.r15]; exact h.run.h15
  have hWA : WrOK s.regs.rbp.toBitVec 24880 := h.run.acc.1
  obtain ⟨ob, hob9, hob, hB, hrdE, hbx3, hbx7, hidxc1b, hidxp, hXlt, hrdl, hlsb, ho6, hgeo⟩ := defn_reads (KAcc.of_geom h.acc hmid.geom) h15 hmid.rep hcst hcr h9 hmid.rbx
  have hbxN : s.regs.rbx.toBitVec.toNat = g'.s.t := by
    rw [hmid.rbx, BitVec.toNat_ofNat]
    exact Nat.mod_eq_of_lt (Nat.lt_trans (live_facts2 hmid.rep.1 hcst).2.2.2.2 (by decide))
  refine wpS_r9_r8 hob9 h8 ?_
  simp only [Mem, HwC, KCells, StoreCells2] at hmem ⊢
  rw [show (KView.withEnv W).envCells y.S y.B g'.x.env = ConLecheX86.Prove.Env.EnvCells y.S g'.x.env from rfl] at hmem ⊢
  simp only [ConLecheX86.Prove.Env.EnvCells] at hmem ⊢
  rw [← h15] at hmem ⊢
  xrun hk stops ["wm_run__c_lim"]
  ·
    rename_i hcmp
    obtain ⟨mm, hne⟩ := defn_len_ne hmid.rep hcst hcr hob hmid.rbx hcmp
    refine exit_in (exit_lab hK hF h hm .stop rfl ?_)
    intro m' hm'
    refine ⟨g', hmid.did (l' := .stop) (s' := g'.s) (w' := g'.w) (defn_len hne.1 hne.2) (Option.isSome_iff_exists.mpr ⟨_, hcst⟩) rfl rfl hmid.df rfl rfl
      ⟨hmid.rbx, hmid.r13, hmid.r12, trivial⟩ (hmid.hw' (by simp)), ?_⟩
    simp only [Mem, HwC, KCells, StoreCells2]
    rw [show (KView.withEnv W).envCells y.S y.B g'.x.env = ConLecheX86.Prove.Env.EnvCells y.S g'.x.env from rfl]
    simp only [ConLecheX86.Prove.Env.EnvCells]
    rw [← h15]
    exact hm'
  ·
    rename_i hcmp hub
    have hl := defn_len_eq hmid.rep hcst hcr hob hmid.rbx hcmp
    obtain ⟨hu0, hw'⟩ := unit_none hmid.hw hub hu
    refine exit_in (exit_lab hK hF h hm .lim rfl ?_)
    intro m' hm'
    refine ⟨{ g' with s := g'.s, w := { g'.w with u := g'.w.u - 1#64 } }, hmid.did (l' := .lim) (s' := g'.s) (defn_lim hl hu0)
      (Option.isSome_iff_exists.mpr ⟨_, hcst⟩) rfl rfl hmid.df rfl rfl ⟨hmid.rbx, hmid.r13, hmid.r12, trivial⟩ hw', ?_⟩
    refine Satisfies.mono ?_ hm'
    simp only [Mem, HwC, KCells, StoreCells2]
    rw [show (KView.withEnv W).envCells y.S y.B g'.x.env = ConLecheX86.Prove.Env.EnvCells y.S g'.x.env from rfl]
    simp only [ConLecheX86.Prove.Env.EnvCells]
    rw [← h15]
    xent
  ·
    rename_i hcmp hub af hnz
    have hl := defn_len_eq hmid.rep hcst hcr hob hmid.rbx hcmp
    obtain ⟨hu0, hw'⟩ := unit_taken hmid.hw hub
    obtain ⟨hv, hlv⟩ := (hW hmid.rep.2.2.2.2 _ _ _ hcst).2 (by rw [← hbxN]; exact ConLecheX86.F2.Prove.Env.u32_ne_zero hnz)
    refine exit_cut (DCut.v { g' with s := { g'.s with u := g'.s.u - 1 }, w := { g'.w with u := g'.w.u - 1#64 } } (g'.x.img.us.getD (g'.s.t + 7) 0#32).toNat) rfl ?_
    intro m' hm'
    refine ⟨⟨hmid.count (defn_kept hl hu0 hv) rfl rfl rfl hw' ⟨rfl, rfl, rfl⟩ ⟨rfl, rfl, hmid.df, rfl, rfl, rfl, rfl, rfl⟩, ?_, hlv⟩, ?_, by show 0 < 3; decide⟩
    · show BitVec.setWidth 64 (g'.x.img.us.getD (s.regs.rbx.toBitVec.toNat + 7) 0#32) = _
      rw [hbxN]; exact zext_ofNat _
    · refine Satisfies.mono ?_ hm'
      simp only [Mem, HwC, KCells, StoreCells2]
      rw [show (KView.withEnv W).envCells y.S y.B g'.x.env = ConLecheX86.Prove.Env.EnvCells y.S g'.x.env from rfl]
      simp only [ConLecheX86.Prove.Env.EnvCells]
      rw [← h15]
      xent
  ·
    rename_i hcmp hub af hz
    have hl := defn_len_eq hmid.rep hcst hcr hob hmid.rbx hcmp
    obtain ⟨hu0, hw'⟩ := unit_taken hmid.hw hub
    have hv := (hW hmid.rep.2.2.2.2 _ _ _ hcst).1 (by rw [← hbxN, hz]; rfl)
    refine exit_cut (DCut.x { g' with s := { g'.s with u := g'.s.u - 1 }, w := { g'.w with u := g'.w.u - 1#64 } } cv x hint) rfl ?_
    intro m' hm'
    refine ⟨⟨hmid.count (defn_own hl hu0 hv) rfl rfl rfl hw' ⟨rfl, rfl, rfl⟩ ⟨rfl, rfl, hmid.df, rfl, rfl, rfl, rfl, rfl⟩, hlx, ⟨o, ?_, rfl, hcr⟩⟩, ?_, by show 2 < 3; decide⟩
    · exact hob9.symm.trans h9
    · refine Satisfies.mono ?_ hm'
      simp only [Mem, HwC, KCells, StoreCells2]
      rw [show (KView.withEnv W).envCells y.S y.B g'.x.env = ConLecheX86.Prove.Env.EnvCells y.S g'.x.env from rfl]
      simp only [ConLecheX86.Prove.Env.EnvCells]
      rw [← h15]
      xent

end

end ConLecheX86.F2.Prove.Head
