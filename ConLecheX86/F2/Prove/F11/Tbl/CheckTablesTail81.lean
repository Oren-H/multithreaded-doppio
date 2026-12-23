import ConLecheX86.F2.Prove.F11.Tbl.CheckTablesTail81Sat
import ConLecheX86.Prove.F11.Tbl.CheckTablesTail81Sat
import ConLecheX86.F2.Prove.F11.G2.Forms
import ConLecheX86.F2.Prove.F11.G4Callees
import ConLecheX86.F2.Prove.F11.KCallees
import ConLecheX86.F2.Prove.F11.LeafForm
import ConLecheX86.F2.Prove.F11.Nest.EForm
import ConLecheX86.F2.Prove.F11.StreamForm
import ConLecheX86.F2.Prove.F11.Tbl.Code
import ConLecheX86.F2.Prove.F11.Tbl.Contracts
import ConLecheX86.F2.Prove.F11.Tier
import ConLecheX86.F2.Prove.F11.TierCall
import ConLecheX86.F2.Prove.F11.TierKeep
import ConLecheX86.F2.Prove.F11.TierKeepW
import ConLecheX86.F2.Prove.F11.View
import ConLecheX86.F2.Prove.F5.HasLooseBVarK
import ConLecheX86.F2.Prove.F7.KArm
import ConLecheX86.F2.Prove.F7.KCall
import ConLecheX86.F2.Prove.F7.KFacts
import ConLecheX86.F2.Prove.F7.KOut
import ConLecheX86.F2.Prove.F7.Knot
import ConLecheX86.F2.Prove.F7.OffCycle
import ConLecheX86.F2.Model2.Copy1
import ConLecheX86.F2.Store.Views2
import ConLecheX86.F2.Gen.OpenIf

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Model.Ind ConLecheX86.Prove.Store
open_if_ns ConLecheX86.Prove.F7
open ConLecheX86.Prove.F11
open_if_ns ConLecheX86.F2.Prove.F7 ConLecheX86.F2.Prove.F11
open_if_ns ConLecheX86.Prove.F11.G2
open_if_ns ConLecheX86.F2.Prove.F11.G2

namespace ConLecheX86.F2.Prove.F11.Tbl.CheckTablesTail81
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F11.Tbl

open_if_ns ConLecheX86.F2.Prove.F11.Tbl
open ConLecheX86.F2.Prove.F11.Tbl.CheckTablesCode (code code_eq_text)
open ConLecheX86.Prove.Exit (GiveUpAt GiveUp)
open ConLecheX86.Prove.Env.Halves (halves words_halves)
open ConLecheX86.Prove.F11.Tbl.CheckTablesAux (allM_cons_true allM_nil hlb_run halves_getD tq_split lo_putW and_ne)
open ConLecheX86.F2.Prove.F11.Tbl.CheckTablesAux
open ConLecheX86.Prove.F11.Tbl.CheckTablesHdr (live_ent hdrD_of_ent bit8_toNat fld8_lt hi16_toNat fld16_lt hi16_eq_iff hi16_shr liveNm_ext)
open ConLecheX86.F2.Prove.F11.Tbl.CheckTablesHdr
open ConLecheX86.Prove.F11.Tbl.CheckTables151 (TQes tqes_of Frame W frame7 wpS_ent ro_rd frame_weak any_frame any_absorb)
open ConLecheX86.F2.Prove.F11.Tbl.CheckTables151
open ConLecheX86.Prove.F11.Tbl.CheckTablesTail81 (exitS_ent81 flag0_81 flag1_81 flag2_81 lo32_put81 u_eq81 sat81w_ge sat81w_inc sat81w_lt)

variable [XHost] (T : TierI)

/-- **Body `j`'s check from its four parts**: no free variable, the level parameters, the constants, the bound. -/
theorem body_ok81 {fe : EnvV} {t : ProjTableH} {b : Handle} {σ σ1 σ2 σ4 : RState} {lps : List Handle} {v4 : Bool}
    (hlpe : t.levelParams = lps) (hl : LiveE σ.store b) (hfv : σ.store.hasFV b = false)
    (hM1 : @allLevelParamsDefined RState T.I lps b σ = .ok (true, σ1))
    (hM2 : @constsResolveFFastF2 RState T.I fe b σ1 = .ok (true, σ2))
    (h4 : @looseBVarsBoundedFast RState T.I coreWalkFuel (t.numParams + 1) b σ2 = .ok (v4, σ4)) :
    @CtModel.bodyCheck RState T.I fe t b σ = .ok (v4, σ4) := by
  have h1 : (@hasFvarFast RState T.I coreWalkFuel b) σ = .ok (false, σ) := by
    have := @CtModel.hasFvarFast_ok RState T.I coreWalkFuel σ b (by rw [T.store_eq]; exact hl)
    rw [T.store_eq, hfv] at this
    exact this
  rw [← hlpe] at hM1
  have := bodyCheck_run h1 hM1 hM2 h4
  simpa using this

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
/-- **The tail.** `s` is the state at the cut `ib_check_tables__body` (ghost `g`, `j < numFields`), `bw` the
body handle in `16(%rsp)`, `f1` the flag word in `8(%rsp)` after `all_lparams_defined` (`hf1`: nonzero only if the
header bit `F_FVAR` is clear and `all_lparams_defined` said yes), `u` the state at `consts_resolve`'s return
(`hres2`: `rax` is its answer `v2`), `x2 σ2 φ2` the image, model state and fuel after the two calls. -/
theorem tail {k : Nat} (hk : XInfixAt code k) (nd : Nat)
    (hhlb : (F2.Prove.F5.HasLooseBVar.hlbInKV T.V nd).Meets 0
      (Kraken.Labels.label! "has_loose_bvar_in"))
    (es : List (Option ProjTableH))
    (hdr : List (BitVec 64)) (a : IArgs T CtA) (R : SepProp) (ra : Int64) (t : MachineData)
    (hargs : (checkTablesC T nd).args a t.noMem) (hacc : (checkTablesC T nd).acc a t.noMem)
    (hal : t.regs.rsp.toBitVec.toNat % 16 = 8)
    (hes : TQes a.a.pa a.a.p a.a.ts a.a.q a.a.ws es) (hhdr : InRO a.a.R a.a.pa hdr)
    (hsh : ShapeHdr a.a.R a.a.b a.a.p hdr) (g : BG T)
    (s : MachineData) (hpre : (cuts T nd es hdr a R ra t).pre (.body g) s)
    (hjlt : g.j < g.t.numFields) (hjb : g.j < g.t.bodies.size)
    (hlb : LiveE g.σ.store g.t.bodies[g.j])
    (bw : BitVec 64) (hbwn : bw.toNat = g.t.bodies[g.j])
    (v1 v2 : Bool) (σ1 σ2 : RState) (x2 : KImg T.V) (φ2 : Nat)
    (hM1 : @allLevelParamsDefined RState T.I a.a.p.lps g.t.bodies[g.j] g.σ = .ok (v1, σ1))
    (hM2 : @constsResolveFFastF2 RState T.I a.fe g.t.bodies[g.j] σ1 = .ok (v2, σ2))
    (hrep2 : KRep T.V a.fe x2 σ2) (hG2 : KGeom T.V g.x x2) (hX2 : g.σ.store.Ext σ2.store)
    (hΦ2 : φ2 ≤ g.φ) (hX2_pk : ConLecheX86.F2.Prove.F7.KPadsKept g.σ.store σ2.store g.x.img x2.img)
    (f1 : BitVec 64)
    (hf1 : BitVec.setWidth 32 f1 ≠ 0#32 →
      (BitVec.setWidth 32 (ConLecheX86.Prove.Store.hdrAt g.x.img.us g.t.bodies[g.j]) &&& 256#32 == 0#32) = true ∧ v1 = true)
    (u : MachineData)
    (hursp : u.regs.rsp = s.regs.rsp) (hurbx : u.regs.rbx = s.regs.rbx) (hurbp : u.regs.rbp = s.regs.rbp)
    (hur12 : u.regs.r12 = s.regs.r12) (hur13 : u.regs.r13 = s.regs.r13) (hur14 : u.regs.r14 = s.regs.r14)
    (hur15 : u.regs.r15 = s.regs.r15) (hudf : u.df = false) (hukept : Kept t u)
    (hres2 : u.regs.rax.toBitVec.toNat = v2.toNat) :
    wpS (⸨prog|
      andl %eax, 8(%rsp)
      movq 16(%rsp), %rdx
      movl 0(%r15,%rdx,4), %eax
      andl $4294901760, %eax
      cmpl $4294901760, %eax
      je ib_check_tables__sat
      shrl $16, %eax
      movl 8(%r13), %ecx
      addq $1, %rcx
      cmpq %rcx, %rax
      ja ib_check_tables__fail
      jmp ib_check_tables__bound⸩)
    (fun s' => Runs
        (Host.addrOf (k + List.length ConLecheX86.F2.Prove.F11.Tbl.CheckTablesCode.b0 + List.length ConLecheX86.F2.Prove.F11.Tbl.CheckTablesCode.b1 +
          List.length ConLecheX86.F2.Prove.F11.Tbl.CheckTablesCode.b2)) s'
        ((cuts T nd es hdr a R ra t).Tgt ((checkTablesC T nd).Outcome 0 a R ra t)
          ((a.a.p.members.length - g.i) * W + (g.t.numFields - g.j))))
    (fun a' s' => Runs a' s'
        ((cuts T nd es hdr a R ra t).Tgt ((checkTablesC T nd).Outcome 0 a R ra t)
          ((a.a.p.members.length - g.i) * W + (g.t.numFields - g.j))))
    u
    (SepProp.Satisfies (((s.regs.rsp.toBitVec + 8#64) ↦₆₄ f1) ∗
      KCells T.V a.S a.B x2 ∗ KnotWords a.S a.lim φ2 false ∗ ROCells a.a.R ∗
      memRegion a.lo (s.regs.rsp.toBitVec.toNat - a.lo.toNat) ∗
      ((s.regs.rsp.toBitVec + 16#64) ↦₆₄ bw) ∗
      Frame ra t s.regs.rsp.toBitVec ∗
      (s.regs.rsp.toBitVec ↦₆₄ BitVec.ofNat 64 g.j) ∗
      IbRoom a.S a.rb a.rt a.rl ∗
      (s.regs.rbx.toBitVec ↦₆₄* a.a.ws.take g.o) ∗
      X86WP.Heap.pointsToWords32 s.regs.r13.toBitVec (halves ((a.a.ws.drop g.o).take (tabWords g.t.numFields))) ∗
      ((s.regs.r13.toBitVec + BitVec.ofNat 64 (8 * tabWords g.t.numFields)) ↦₆₄*
        a.a.ws.drop (g.o + tabWords g.t.numFields)) ∗
      (s.regs.rbp.toBitVec ↦₆₄ᵣ* hdr) ∗ R)) := by
  obtain ⟨⟨htsp, hrbx, hrbp, h14, h15, hdf, hkept⟩, hi12, hlt, hr13, ⟨hil, htb⟩, hwo, hob, hjn, hdone, hbd,
    hrep, hgeo, hka, hext, hφ, hext_pk⟩ := id hpre
  obtain ⟨hS, hB, -, hrep0, hφt, hlim, hneed, hroom⟩ := id hargs
  obtain ⟨hka0, hra, ⟨hrR, hrQ⟩, harea⟩ := id hacc
  obtain ⟨hesl, hts, hwl, hqb, hw0, hent⟩ := id hes
  obtain ⟨hhl9, hK, hnP, -, -, hlps, hms⟩ := id hsh
  have hesi := hent g.i hil
  rw [htb] at hesi
  obtain ⟨hnm, hlpe, hnpe, o', hwo', hok, hol, htab⟩ := hesi
  have hlen : a.a.ws.length ≤ 2 ^ 61 := by omega
  have h2w : 2 ≤ tabWords g.t.numFields := by unfold tabWords; omega
  have hoo : o' = g.o := by
    rw [hwo] at hwo'
    have h := congrArg BitVec.toNat hwo'
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat] at h
    have := a.a.q.isLt
    omega
  subst hoo
  obtain ⟨htwl, -, htnf, htnp, hsz, htbj⟩ := htab
  have hneed' : a.lo.toNat + (64 + nd) ≤ t.regs.rsp.toBitVec.toNat := hneed
  replace harea : StackArea a.lo t.regs.rsp.toBitVec := harea
  have hs56 : s.regs.rsp.toBitVec.toNat + 56 = t.regs.rsp.toBitVec.toNat := by
    have h1 : t.regs.rsp.toBitVec.toNat = (s.regs.rsp.toBitVec.toNat + 56) % 2 ^ 64 := by
      rw [htsp, BitVec.toNat_add]; rfl
    have := t.regs.rsp.toBitVec.isLt
    have := harea.2.1
    omega
  have hts56 : t.regs.rsp.toBitVec - 56#64 = s.regs.rsp.toBitVec := by
    rw [htsp]; exact BitVec.add_sub_cancel _ _
  obtain ⟨hsr, hsw⟩ := harea.guard (slack := 56) (by omega)
  rw [hts56] at hsr hsw
  have hRt : RdOK s.regs.r13.toBitVec (4 * (halves ((a.a.ws.drop g.o).take (tabWords g.t.numFields))).length) := by
    rw [ConLecheX86.Prove.Env.Halves.length_halves, List.length_take, List.length_drop, hr13]
    exact hrQ.sub (8 * g.o) _ (by omega)
  have hB' : s.regs.r15.toBitVec = a.B := by rw [h15]; exact hB
  have hhl : (halves ((a.a.ws.drop g.o).take (tabWords g.t.numFields))).length =
      4 + 2 * ((g.t.numFields + 1) / 2) := by
    rw [ConLecheX86.Prove.Env.Halves.length_halves, htwl]; omega
  have hnp32 : g.t.numParams < 2 ^ 32 := by rw [hnpe, ← hnP]; exact (hi32 hdr 1).isLt
  have hnpw : (BitVec.setWidth 64 ((halves ((a.a.ws.drop g.o).take (tabWords g.t.numFields))).getD 2 0#32)).toNat =
      g.t.numParams := by
    rw [BitVec.toNat_setWidth, halves_getD]
    show (BitVec.setWidth 32 (((a.a.ws.drop g.o).take (tabWords g.t.numFields)).getD 1 0#64)).toNat % 2 ^ 64 = _
    rw [BitVec.toNat_setWidth, htnp, Nat.mod_eq_of_lt hnp32,
      Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le hnp32 (by decide))]
  obtain ⟨vb, hvb⟩ := Option.isSome_iff_exists.mp hlb
  have hlb2 : LiveE σ2.store g.t.bodies[g.j] := hlb.ext hX2
  obtain ⟨vb2, hvb2⟩ := Option.isSome_iff_exists.mp hlb2
  obtain ⟨-, hb2', hb32⟩ := live_bounds hrep2.1 hvb2
  replace hb2' := (fun (n : Nat) (h : n + 2 ≤ x2.img.us.length) => h) g.t.bodies[g.j] hb2'
  replace hb32 := (fun (n : Nat) (h : n < 2 ^ 32) => h) g.t.bodies[g.j] hb32
  have hRa2 : RdOK s.regs.r15.toBitVec (4 * x2.img.us.length) := by
    rw [hB']; exact RdOK.of_wr (hka.of_geom hG2).1.2.1
  have hbwl2 : bw.toNat < x2.img.us.length := by omega
  have hcore : BitVec.setWidth 32 f1 ≠ 0#32 → BitVec.setWidth 32 u.regs.rax.toBitVec ≠ 0#32 → ∀ v4 σ4,
      @looseBVarsBoundedFast RState T.I coreWalkFuel (g.t.numParams + 1) g.t.bodies[g.j] σ2 = .ok (v4, σ4) →
      @CtModel.bodyCheck RState T.I a.fe g.t g.t.bodies[g.j] g.σ = .ok (v4, σ4) := by
    intro h1 h2 v4 σ4 h4
    obtain ⟨hcb, hv1⟩ := hf1 h1
    have hv2 := resB_true hres2 (beq_eq_false_iff_ne.mpr h2)
    subst hv1 hv2
    exact body_ok81 T hlpe hlb (nofv_of_bit hrep.1 hvb (beq_iff_eq.mp hcb)) hM1 hM2 h4
  have hMM : (BitVec.setWidth 32 f1 ≠ 0#32 → BitVec.setWidth 32 u.regs.rax.toBitVec ≠ 0#32 → ∀ v4 σ4,
      @looseBVarsBoundedFast RState T.I coreWalkFuel (g.t.numParams + 1) g.t.bodies[g.j] σ2 = .ok (v4, σ4) →
      @CtModel.bodyCheck RState T.I a.fe g.t g.t.bodies[g.j] g.σ = .ok (v4, σ4)) ∧
      BodyDone T.I a.fe g.t g.σi g.j g.σ ∧ TabDone T.I a.fe a.a.ts es a.σ g.i g.σi := ⟨hcore, hbd, hdone⟩
  clear hcore hbd hdone hM1 hM2 hf1
  refine wpS_congr (u_eq81 hursp hurbx hurbp hur12 hur13 hur14 hur15 hudf) ?_
  simp only [Frame, ConLecheX86.F2.Prove.F7.KCells, StoreCells2]
  rw [← hB']
  xrun hk stops ["ib_check_tables__sat", "ib_check_tables__fail", "ib_check_tables__bound"]
  · rename_i hsatw
    rw [hbwn, ← lo32_hdrAt_ct x2.img.us g.t.bodies[g.j]] at hsatw
    have hsat : σ2.store.lbr g.t.bodies[g.j] = satLbr := (rng_read81 hrep2.1 hvb2).1 ((hi16_eq_iff _).1 hsatw)
    obtain ⟨hcore, -, -⟩ := hMM
    refine exitS_ent81 ?_ (at_sat T hk nd hhlb es hdr a R ra t hargs hacc hal hes hhdr hsh g s hpre hjlt hjb bw hbwn
      σ2 x2 φ2 hrep2 hG2 hX2 hΦ2 hX2_pk hsat
      (putW f1 0 Width.W32 (BitVec.setWidth 32 f1 &&& BitVec.setWidth 32 u.regs.rax.toBitVec))
      (fun hnz σ4 h4 => hcore (flag2_81 hnz).1 (flag2_81 hnz).2 true σ4 h4) _ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_)
    all_goals try (first | rfl | exact hukept)
    intro m hm
    simp only [ConLecheX86.F2.Prove.F7.KCells, StoreCells2, Frame]
    rw [← hB']
    xsep hm
  · refine at_fail T hk nd es hdr a R ra t _ _ _ ?_ ?_ ?_ ?_ ?_
    · exact h14
    · exact h15
    · rfl
    · exact hukept
    · intro m hm
      xdrop81 hm
  ·
    have hns : (x2.img.us.getD bw.toNat 0#32 &&& 4294901760#32 ==
        4294901760#32) = false := by assumption
    have hle : (BitVec.setWidth 64 ((halves ((a.a.ws.drop g.o).take (tabWords g.t.numFields))).getD 2 0#32) +
        1#64).ult (BitVec.setWidth 64 ((x2.img.us.getD bw.toNat 0#32 &&&
          4294901760#32) >>> 16)) = false := by assumption
    rw [hbwn, ← lo32_hdrAt_ct x2.img.us g.t.bodies[g.j]] at hns hle
    have hf : ConLecheX86.Prove.Store.fld (ConLecheX86.Prove.Store.hdrAt x2.img.us g.t.bodies[g.j]) 16 16 ≠ 65535 :=
      fun h => beq_eq_false_iff_ne.mp hns ((hi16_eq_iff _).2 h)
    obtain ⟨hns2, hfl⟩ := (rng_read81 hrep2.1 hvb2).2 hf
    have hA : (BitVec.setWidth 64 ((halves ((a.a.ws.drop g.o).take (tabWords g.t.numFields))).getD 2 0#32) +
        1#64).toNat = g.t.numParams + 1 := by
      rw [BitVec.toNat_add, hnpw]
      have h1 : (1#64).toNat = 1 := rfl
      rw [h1]
      exact Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le (Nat.succ_lt_succ hnp32) (by decide))
    have hBv : (BitVec.setWidth 64 ((BitVec.setWidth 32 (ConLecheX86.Prove.Store.hdrAt x2.img.us g.t.bodies[g.j]) &&& 4294901760#32) >>>
        16)).toNat = σ2.store.lbr g.t.bodies[g.j] := by
      have h1 := ((BitVec.setWidth 32 (ConLecheX86.Prove.Store.hdrAt x2.img.us g.t.bodies[g.j]) &&& 4294901760#32) >>> 16).isLt
      rw [BitVec.toNat_setWidth, hi16_shr, hfl]
      rw [hi16_shr, hfl] at h1
      exact Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le h1 (by decide))
    have h3 : ¬ ((BitVec.setWidth 64 ((halves ((a.a.ws.drop g.o).take (tabWords g.t.numFields))).getD 2 0#32) +
        1#64).toNat < (BitVec.setWidth 64 ((BitVec.setWidth 32 (ConLecheX86.Prove.Store.hdrAt x2.img.us g.t.bodies[g.j]) &&&
          4294901760#32) >>> 16)).toNat) := of_decide_eq_false hle
    rw [hA, hBv] at h3
    have hle2 : σ2.store.lbr g.t.bodies[g.j] ≤ g.t.numParams + 1 := by omega
    have hlbf : @looseBVarsBoundedFast RState T.I coreWalkFuel (g.t.numParams + 1) g.t.bodies[g.j] σ2 =
        .ok (true, σ2) := by
      have h := @CtModel.looseBVarsBoundedFast_ok_cut RState T.I coreWalkFuel (g.t.numParams + 1) σ2
        g.t.bodies[g.j] (by rw [T.store_eq]; exact hlb2) (by rw [T.store_eq]; exact hns2)
      rw [T.store_eq, decide_eq_true hle2] at h
      exact h
    obtain ⟨hcore, -, -⟩ := hMM
    refine exitS_ent81 ?_ (at_bound T hk nd es hdr a R ra t hargs hacc g s hpre hjlt hjb σ2 x2 φ2 bw
      (putW f1 0 Width.W32 (BitVec.setWidth 32 f1 &&& BitVec.setWidth 32 u.regs.rax.toBitVec))
      hrep2 hG2 hX2 hΦ2 hX2_pk (fun hnz => hcore (flag2_81 hnz).1 (flag2_81 hnz).2 true σ2 hlbf)
      _ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_)
    all_goals try (first | rfl | exact hukept)
    intro m hm
    simp only [ConLecheX86.F2.Prove.F7.KCells, StoreCells2, Frame]
    rw [← hB']
    xsep hm

end ConLecheX86.F2.Prove.F11.Tbl.CheckTablesTail81
