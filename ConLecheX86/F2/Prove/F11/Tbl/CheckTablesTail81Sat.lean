import ConLecheX86.F2.Prove.F11.Tbl.CheckTablesTail81Bound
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
import ConLecheX86.F2.Prove.F7.KPadsKeptLaws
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

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
/-- **`ib_check_tables__sat`.** `s`: the state at the cut (ghost `g`, `j < numFields`); `u`: the state at the
label, its loop registers `s`'s and `rdx` the body handle `bw`; `fc`: the flag word; `x2 σ2 φ2`: the image, model
state and fuel after `consts_resolve`; `hsat`: body `j`'s range field is saturated; `hfc`: a nonzero flag and a
`true` bound make `bodyCheck` of body `j` `true`. -/
theorem at_sat {k : Nat} (hk : XInfixAt code k) (nd : Nat)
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
    (bw : BitVec 64) (hbwn : bw.toNat = g.t.bodies[g.j])
    (σ2 : RState) (x2 : KImg T.V) (φ2 : Nat)
    (hrep2 : KRep T.V a.fe x2 σ2) (hG2 : KGeom T.V g.x x2) (hX2 : g.σ.store.Ext σ2.store) (hΦ2 : φ2 ≤ g.φ) (hX2_pk : ConLecheX86.F2.Prove.F7.KPadsKept g.σ.store σ2.store g.x.img x2.img)
    (hsat : σ2.store.lbr g.t.bodies[g.j] = satLbr)
    (fc : BitVec 64)
    (hfc : BitVec.setWidth 32 fc ≠ 0#32 → ∀ σ4,
      @looseBVarsBoundedFast RState T.I coreWalkFuel (g.t.numParams + 1) g.t.bodies[g.j] σ2 = .ok (true, σ4) →
      @CtModel.bodyCheck RState T.I a.fe g.t g.t.bodies[g.j] g.σ = .ok (true, σ4))
    (u : MachineData)
    (hursp : u.regs.rsp = s.regs.rsp) (hurbx : u.regs.rbx = s.regs.rbx) (hurbp : u.regs.rbp = s.regs.rbp)
    (hur12 : u.regs.r12 = s.regs.r12) (hur13 : u.regs.r13 = s.regs.r13) (hur14 : u.regs.r14 = s.regs.r14)
    (hur15 : u.regs.r15 = s.regs.r15) (hudf : u.df = false) (hukept : Kept t u)
    (hurdx : u.regs.rdx.toBitVec = bw) :
    ExitS (fun a' s' => Runs a' s'
        ((cuts T nd es hdr a R ra t).Tgt ((checkTablesC T nd).Outcome 0 a R ra t)
          ((a.a.p.members.length - g.i) * W + (g.t.numFields - g.j))))
      (Kraken.Labels.label! "ib_check_tables__sat") u
      (SepProp.Satisfies (((s.regs.rsp.toBitVec + 8#64) ↦₆₄ fc) ∗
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
  obtain ⟨⟨htsp, hrbx, hrbp, h14, h15, hdf, hkept⟩, hi12, hlt, hr13, ⟨hil, htb⟩, hwo, hob, -, -, -,
    -, -, hka, hext, hφ, hext_pk⟩ := id hpre
  obtain ⟨hS, hB, ⟨-, -, -, -, -, hbl⟩, -, hφt, hlim, hneed, -⟩ := id hargs
  obtain ⟨-, -, ⟨-, hrQ⟩, harea⟩ := id hacc
  obtain ⟨-, hts, -, hqb, -, hent⟩ := hes
  obtain ⟨-, -, hnP, -, -, -, -⟩ := hsh
  have hesi := hent g.i hil
  rw [htb] at hesi
  obtain ⟨-, -, hnpe, o', hwo', -, hol, htab⟩ := hesi
  have hlen : a.a.ws.length ≤ 2 ^ 61 := by omega
  have h2w : 2 ≤ tabWords g.t.numFields := by unfold tabWords; omega
  have hoo : o' = g.o := by
    rw [hwo] at hwo'
    have h := congrArg BitVec.toNat hwo'
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat] at h
    have := a.a.q.isLt
    omega
  subst hoo
  obtain ⟨htwl, -, -, htnp, -, -⟩ := htab
  have hneed' : a.lo.toNat + (64 + nd) ≤ t.regs.rsp.toBitVec.toNat := hneed
  replace harea : StackArea a.lo t.regs.rsp.toBitVec := harea
  have hs56 : s.regs.rsp.toBitVec.toNat + 56 = t.regs.rsp.toBitVec.toNat := by
    have h1 : t.regs.rsp.toBitVec.toNat = (s.regs.rsp.toBitVec.toNat + 56) % 2 ^ 64 := by
      rw [htsp, BitVec.toNat_add]; rfl
    have := t.regs.rsp.toBitVec.isLt
    have := harea.2.1
    omega
  have harea8 : StackArea a.lo (s.regs.rsp.toBitVec - 8#64) := by
    have h := harea.below (n := 64) (by omega)
    rwa [show t.regs.rsp.toBitVec - BitVec.ofNat 64 64 = s.regs.rsp.toBitVec - 8#64 by
      rw [htsp]; bv_omega] at h
  have hRt : RdOK s.regs.r13.toBitVec
      (4 * (halves ((a.a.ws.drop g.o).take (tabWords g.t.numFields))).length) := by
    rw [ConLecheX86.Prove.Env.Halves.length_halves, List.length_take, List.length_drop, hr13]
    exact hrQ.sub (8 * g.o) _ (by omega)
  have hhl : (halves ((a.a.ws.drop g.o).take (tabWords g.t.numFields))).length =
      4 + 2 * ((g.t.numFields + 1) / 2) := by
    rw [ConLecheX86.Prove.Env.Halves.length_halves, htwl]; omega
  have hnp32 : g.t.numParams < 2 ^ 32 := by rw [hnpe, ← hnP]; exact BitVec.isLt _
  have hv2 : ((halves ((a.a.ws.drop g.o).take (tabWords g.t.numFields))).getD 2 0#32).toNat =
      g.t.numParams := by
    rw [halves_getD]
    show (BitVec.setWidth 32 (((a.a.ws.drop g.o).take (tabWords g.t.numFields)).getD 1 0#64)).toNat = _
    rw [BitVec.toNat_setWidth, htnp]
    exact Nat.mod_eq_of_lt hnp32
  have hwf2 : σ2.store.WF := hrep2.1.wf
  have htmem : g.t ∈ a.a.ts := by
    rw [hts, List.mem_filterMap]; exact ⟨_, List.getElem_mem hil, htb⟩
  have hlb2 : LiveE σ2.store g.t.bodies[g.j] :=
    ((hbl g.t htmem _ (Array.getElem_mem_toList hjb)).ext hext).ext hX2
  obtain ⟨nv, hnv⟩ := Option.isSome_iff_exists.mp hlb2
  have hdec : (σ2.store.decodeE g.t.bodies[g.j]).isSome :=
    ConLecheX86.Link.decodeE_isSome_of_view hwf2 hnv
  have hwfI : (@IndCtx.store RState T.I σ2).WF := by rw [T.store_eq]; exact hwf2
  have hlbI : LiveE (@IndCtx.store RState T.I σ2) g.t.bodies[g.j] := by rw [T.store_eq]; exact hlb2
  have hsatI : (@IndCtx.store RState T.I σ2).lbr g.t.bodies[g.j] = satLbr := by
    rw [T.store_eq]; exact hsat
  have hdx : u.regs.rdx.toBitVec.toNat = g.t.bodies[g.j] := by rw [hurdx]; exact hbwn
  have hPk := And.intro hfc (And.intro hsatI (And.intro hnv hdec))
  clear hfc hsat hsatI hnv hdec hbl hent hwo' hwo
  rw [u_eq81 hursp hurbx hurbp hur12 hur13 hur14 hur15 hudf]
  xrun hk stops ["ib_check_tables__bound", "ib_check_tables__fail"]
  case ht =>
    obtain ⟨hfc, -, -, -⟩ := hPk
    have hb : ((BitVec.setWidth 64 ((halves ((a.a.ws.drop g.o).take (tabWords g.t.numFields))).getD 2 0#32) + 1#64) >>> 32 == 0#64) = false := by
      assumption
    have hbig : 2 ^ 32 ≤ g.t.numParams + 1 := by
      have h1 := sat81w_ge hb
      rw [sat81w_inc, hv2] at h1
      exact h1
    have hlbf := @CtModel.looseBVarsBoundedFast_ok_big RState T.I (g.t.numParams + 1) σ2 g.t.bodies[g.j]
      hwfI hlbI hbig
    have hAB := at_bound T hk nd es hdr a R ra t hargs hacc g s hpre hjlt hjb σ2 x2 φ2 bw fc hrep2 hG2 hX2 hΦ2 hX2_pk
      (fun h => hfc h σ2 hlbf)
    refine exitS_ent81 (fun m hm => ?_) (hAB _ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_)
    · first | exact hm | xsep hm
    all_goals first | rfl | exact hukept
  obtain ⟨hfc, hsatI, hnv, hdec⟩ := hPk
  have hb : (BitVec.setWidth 64 ((halves ((a.a.ws.drop g.o).take (tabWords g.t.numFields))).getD 2 0#32) + 1#64) >>> 32 = 0#64 := by
    assumption
  have hsmall : g.t.numParams + 1 < 2 ^ 32 := by
    have h1 := sat81w_lt hb
    rw [sat81w_inc, hv2] at h1
    exact h1
  obtain ⟨v0, hv0, hlbf⟩ := @CtModel.looseBVarsBoundedFast_ok_sat RState T.I (g.t.numParams + 1) σ2
    g.t.bodies[g.j] hwfI hlbI hsatI (by omega) hsmall
  rw [T.store_eq] at hv0
  have hrun := hlb_run (σ := σ2) (w := 2 ^ 32 - 1) (by decide) hv0
  xcallK hhlb with (⟨a.S, a.B, a.fe, x2, σ2, φ2, false, a.lo, a.lim,
      ⟨g.t.numParams + 1, 2 ^ 32 - 1, g.t.bodies[g.j]⟩⟩ : KArgs T.V F2.Prove.F5.HasLooseBVar.HLB)
    (frame := F1)
  case hmem => delta ConLecheX86.F2.Prove.F7.KAt; dsimp only; xent
  case h14 => show s.regs.r14.toBitVec = a.S; rw [h14]; exact hS
  case h15 => show s.regs.r15.toBitVec = a.B; rw [h15]; exact hB
  case hregs =>
    refine ⟨?_, ?_, hdx, hdec⟩
    · show (BitVec.setWidth 64 ((halves ((a.a.ws.drop g.o).take (tabWords g.t.numFields))).getD 2 0#32) +
        1#64).toNat = _
      rw [sat81w_inc, hv2]
    · first | rfl | decide
  case hrep => exact hrep2
  case hn => exact Nat.le_trans hΦ2 (Nat.le_trans hφ hφt)
  case htop => exact Nat.le_trans hΦ2 (Nat.le_trans hφ hφt)
  case hlo => exact hlim
  case hneed => show a.lo.toNat + nd + 8 ≤ s.regs.rsp.toBitVec.toNat; omega
  case hacc => exact hka.of_geom hG2
  case hxacc => trivial
  case harea => exact harea8
  case hal => show s.regs.rsp.toBitVec.toNat % 16 = 0; omega
  case hdf => rfl
  case hend =>
    intro ra' a' s' hg' hm'
    refine Runs.done (Or.inl (ConLecheX86.F2.Prove.F11.ibC.out_end_of T hg' ?_ ?_ hukept ?_))
    · rw [F7.callEntry_r14]; exact h14
    · rw [F7.callEntry_r15]; exact h15
    · xdrop81 hm'
  case hret =>
    intro s1 v σ1 x1 φ1 hM1 hres1 hrep1 hgeo1 hext1 hφ1 hext1_pk
    have hM1' := hM1.symm.trans hrun
    clear hM1 hrun hv0
    simp only [Except.ok.injEq, Prod.mk.injEq] at hM1'
    obtain ⟨hvv, hσσ⟩ := hM1'
    subst v
    subst σ1
    delta ConLecheX86.F2.Prove.F7.KAt; dsimp only
    refine wpS_ent (P' := ((s.regs.rsp.toBitVec + 8#64) ↦₆₄ fc) ∗
        KCells T.V a.S a.B x1 ∗ KnotWords a.S a.lim φ1 false ∗ ROCells a.a.R ∗
        memRegion a.lo (s.regs.rsp.toBitVec.toNat - a.lo.toNat) ∗
        ((s.regs.rsp.toBitVec + 16#64) ↦₆₄ bw) ∗
        Frame ra t s.regs.rsp.toBitVec ∗
        (s.regs.rsp.toBitVec ↦₆₄ BitVec.ofNat 64 g.j) ∗
        IbRoom a.S a.rb a.rt a.rl ∗
        (s.regs.rbx.toBitVec ↦₆₄* a.a.ws.take g.o) ∗
        X86WP.Heap.pointsToWords32 s.regs.r13.toBitVec (halves ((a.a.ws.drop g.o).take (tabWords g.t.numFields))) ∗
        ((s.regs.r13.toBitVec + BitVec.ofNat 64 (8 * tabWords g.t.numFields)) ↦₆₄*
          a.a.ws.drop (g.o + tabWords g.t.numFields)) ∗
        (s.regs.rbp.toBitVec ↦₆₄ᵣ* hdr) ∗ R) (by xent) ?_
    have hPk2 := And.intro hlbf hfc
    clear hlbf hfc
    xrun hk stops ["ib_check_tables__bound", "ib_check_tables__fail"]
    case ht =>
      refine at_fail T hk nd es hdr a R ra t _ _ _ ?_ ?_ ?_ ?_ ?_
      · exact h14
      · exact h15
      · rfl
      · exact hukept
      · intro m hm
        exact F7.any_absorb (F7.any_absorb (F7.any_absorb (F7.any_absorb (F7.any_absorb
          (F7.any_absorb (F7.any_absorb (F7.any_absorb (F7.any_absorb (F7.any_absorb (F7.any_absorb
            (F7.any_absorb (F7.any_frame hm))))))))))))
    obtain ⟨hlbf, hfc⟩ := hPk2
    have hvf := resB_false hres1 (by assumption)
    subst hvf
    have hAB := at_bound T hk nd es hdr a R ra t hargs hacc g s hpre hjlt hjb σ2 x1 φ1 bw fc hrep1
      (hG2.trans hgeo1) hX2 (Nat.le_trans hφ1 hΦ2)
      (ConLecheX86.F2.Prove.F7.KPadsKept.trans hX2 hext1 hX2_pk hext1_pk) (fun h => hfc h σ2 hlbf)
    refine exitS_ent81 (fun m hm => ?_) (hAB _ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_)
    · exact hm
    all_goals first | rfl | exact hukept

end ConLecheX86.F2.Prove.F11.Tbl.CheckTablesTail81
