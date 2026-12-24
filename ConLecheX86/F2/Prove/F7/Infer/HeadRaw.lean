import ConLecheX86.F2.Prove.F7.Infer.HeadMark
import ConLecheX86.F2.Prove.UwL.RCBase
import ConLecheX86.F2.Prove.Kept.NresBit
import ConLecheX86.Hand.Prove.F7.Infer.LoopTests
import ConLecheX86.F2.Store.GivenUnits

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Prove.Store
open_if_ns ConLecheX86.Prove.Env
open_if_ns ConLecheX86.F2.Prove.Store ConLecheX86.F2.Prove.Env
open ConLecheX86.F2.Prove.Head (rawF)

namespace ConLecheX86.F2.Prove.F7.Infer.Body.App
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F7 ConLecheX86.Prove.F7.Infer ConLecheX86.Prove.F7.Infer.Body

open_if_ns ConLecheX86.F2.Prove.F7 ConLecheX86.F2.Prove.F7.Infer

/-- The words of a name node lie in the arena. -/
theorem name_lenE {st : Store} {img : StoreImg2} (hok : StoreImgOK2 st img) {n : Nat} {w : NodeN} (h : st.node? n = some (.n w)) :
    n + 5 < img.us.length := by
  obtain ⟨ent, hent, hnode⟩ := node?_eq_some h
  have hsp := (hok.wf2.span n ent hent).2
  have h6 : 6 ≤ ent.node.units := by rw [hnode]; cases w <;> simp [Node.units, Node.small, Node.words]
  have h1 := hok.wf2.top_le
  have h2 := hok.arena.len
  simp only [Handle] at hsp ⊢
  omega

/-- `testl $1024` on a constant's header says whether it is resolved. -/
theorem res_bit {st : Store} {img : StoreImg2} (hok : StoreImgOK2 st img) {h : Nat} (hv : (st.viewE? h).isSome) :
    (img.us.getD h 0#32 &&& 1024#32 == 0#32) = st.resBit h := by
  rw [ConLecheX86.F2.Prove.Kept.guard_eq, ConLecheX86.F2.Prove.Kept.nres_eq_resV hok hv, Bool.not_not]

section

variable [XHost] (L : Lim2) (W : KView) (K : EnvV → Nat → Bool → KnotH) (probeT : EnvV → Bool → Handle → RM (Option Handle))

set_option maxHeartbeats 8000000 in
theorem r_raw {k : Nat} (hk : XInfixAt ConLecheX86.F2.Prove.F7.InferBody.code k) (n : Nat)
    (y : KArgs (ConLecheX86.F2.Prove.F7.KView.withEnv W) HFD) (R : SepProp) (ra : Int64) (t : MachineData) (v : NodeE) (a : HA) :
    (ecuts L W K probeT n y R ra t v).Region ((bodyC L W K n).Outcome 0 y R ra t) (.raw a) := by
  xenter hk
  obtain ⟨hR, hbx, hf, he, hkp, hcty, nm, us, hv⟩ := hpre
  have hG := hR.geo
  obtain ⟨hbp, hsp, hdf, hkept, h14, h15, h12, ⟨hS, hB, hal, hlimt, harea, hslack, hφn, hφt, hd64, hi32⟩,
    hnd16, hnd, hlim, hlargs, hrep, hgeo, hext, hφ, hext_pk, hacc⟩ := id hG
  obtain ⟨⟨f0, b0, hv0⟩, hfn, hargs, hlhd⟩ := hR.app
  simp only [RawMem, ConLecheX86.F2.Prove.UwL.kcells_env, ConLecheX86.F2.Prove.UwL.KRestE, freeW] at hmem ⊢
  dsimp only [HA.g] at hbp hsp hnd16 hnd hlargs hrep hgeo hext hφ hext_pk hacc hmem ⊢
  have h14' : s.regs.r14.toBitVec = y.S := by rw [h14]; exact hS
  have h15' : s.regs.r15.toBitVec = y.B := by rw [h15]; exact hB
  have hok := hrep.1
  have henv : ConLecheX86.F2.Prove.Env.EnvRep y.σ.store y.fe y.x.img y.x.env := hrep.2.2.1.rep
  obtain ⟨hw2, hw3, hd7, ⟨w, hnm⟩, hnm32, hus32, husd, hhd32⟩ := ConLecheX86.F2.Prove.F5c.CtAt.Facts.const_facts hok hv
  obtain ⟨vs, hvl, hcntv, hnl32, htopl, htop4, hcell, hall⟩ := ConLecheX86.F2.Prove.F5c.CtAt.Facts.ls_facts hok husd
  have hnmu := name_lenE hok hnm
  have hrsp := s.regs.rsp.toBitVec.isLt
  have htr := t.regs.rsp.toBitVec.isLt
  have hwB : RdOK s.regs.r15.toBitVec (4 * y.x.img.us.length) := h15' ▸ hacc.1.2.1
  have hwS : WrOK s.regs.r14.toBitVec 4096 := h14' ▸ hacc.1.1
  have hEw : WrOK y.x.env.eb (8 * y.x.env.ews.length) := hacc.2.2.1.1
  have hbpN : s.regs.rbp.toBitVec.toNat = s.regs.rsp.toBitVec.toNat + (a.nd - 4 * a.args.length) := by
    rw [hbp, BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  have hw1 : WrOK s.regs.rsp.toBitVec 48 := harea.2.2.within (by
    simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; unfold cStackSlack at hslack; omega)
  have hdi := hR.rdi
  have hdil : s.regs.rdi.toBitVec.toNat + 7 < y.x.img.us.length := by rw [hdi]; exact hd7
  have hle : LiveE y.σ.store y.a.i := by unfold LiveE; rw [hv0]; rfl
  have hel : s.regs.rbx.toBitVec.toNat + 2 < y.x.img.us.length := by rw [hbx]; have := (live_facts hok hle).2.1; omega
  rw [← h15', ← h14']
  have hback : ∀ (q : MachineData), q.regs.rbp = s.regs.rbp → q.regs.rsp = s.regs.rsp → q.df = s.df → q.regs.r14 = s.regs.r14 → q.regs.r15 = s.regs.r15 →
      q.regs.r12 = s.regs.r12 → q.regs.rdi = s.regs.rdi → q.regs.rsi = s.regs.rsi → q.regs.rdx = s.regs.rdx → q.regs.r13 = s.regs.r13 →
      rawHeadH constTyFirst false y.fe y.a.i a.hd a.args.length y.σ = .ok (none, y.σ) → (ecuts L W K probeT n y R ra t v).pre (.hc a) q :=
    fun q b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 h => ⟨hR.same W b1 b2 b3 Kept.intro b4 b5 b6 b7 b8 b9 b10, fun _ => by rw [he]; exact h⟩
  have hmemb : ∀ (q : MachineData) (m' : DataMem), q.regs.rbp = s.regs.rbp → q.regs.rsp = s.regs.rsp → Satisfies (RawMem W y R ra t (a.g y) (y.σ.store.lbr y.a.i) freeW s) m' →
      Satisfies (RawMem W y R ra t (a.g y) (y.σ.store.lbr y.a.i) freeW q) m' := fun q m' b1 b2 h => by
    unfold RawMem at h ⊢; rw [b1, b2]; exact h
  have HW := fun (_ : Unit) => (⟨hw2, hw3, hcntv⟩ : _ ∧ _ ∧ _)
  have HS := fun (_ : Unit) => (⟨h14', h15'⟩ : _ ∧ _)
  clear hw2 hw3 hcntv h14' h15' hbp
  have hres := res_bit (h := a.hd) hok (by rw [hv]; rfl)
  refine ConLecheX86.F2.Store.Given.wpS_units (B := s.regs.r15.toBitVec) (us := y.x.img.us) (by xent) hwB (fun hU => ?_)
  obtain ⟨rc0, ac0⟩ := hU.unit0 s.regs.rdi.toBitVec (by omega)
  obtain ⟨reh, aeh⟩ := hU.high s.regs.rbx.toBitVec (by omega)
  obtain ⟨rc2, ac2⟩ := hU.unit s.regs.rdi.toBitVec 8 2 rfl (by omega)
  obtain ⟨rc3, ac3⟩ := hU.unit s.regs.rdi.toBitVec 12 3 rfl (by omega)
  xstep 10
  ·
    rename_i hb
    rw [hdi, hres] at hb
    xcut (.hc a)
    · exact hback _ rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (rawHead_no2 hv hkp fun h => by rw [h.1] at hb; exact Bool.noConfusion hb)
    · refine hmemb _ _ rfl rfl ?_
      simp only [RawMem, ConLecheX86.F2.Prove.UwL.kcells_env, ConLecheX86.F2.Prove.UwL.KRestE, freeW]
      rw [← (HS ()).2, ← (HS ()).1]
      exact hm
  ·
    rename_i hb
    have h1 := henv.ovl_len
    xcut (.hc a)
    · refine hback _ rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (rawHead_no2 hv hkp fun h => ?_)
      have h0 : y.fe.ovl = [] := List.isEmpty_iff.1 h.2.1
      rw [h0] at h1
      rw [← h1] at hb; exact absurd hb (by decide)
    · refine hmemb _ _ rfl rfl ?_
      simp only [RawMem, ConLecheX86.F2.Prove.UwL.kcells_env, ConLecheX86.F2.Prove.UwL.KRestE, freeW]
      rw [← (HS ()).2, ← (HS ()).1]
      exact hm
  ·
    rename_i hb
    rw [hbx] at hb
    have h0 := ConLecheX86.Hand.Prove.F7.Infer.LoopTests.lbr_ne_zero16 hok hv0 hb
    xcut (.hc a)
    · exact hback _ rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (rawHead_no1 hv hkp fun h => h0 h.1)
    · refine hmemb _ _ rfl rfl ?_
      simp only [RawMem, ConLecheX86.F2.Prove.UwL.kcells_env, ConLecheX86.F2.Prove.UwL.KRestE, freeW]
      rw [← (HS ()).2, ← (HS ()).1]
      exact hm
  ·
    rename_i hb
    have h0 := ult_tE hb
    xcut (.hc a)
    · refine hback _ rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (rawHead_no1 hv hkp fun h => ?_)
      have h2 := h.2
      simp only [BitVec.toNat_ofNat] at h0
      omega
    · refine hmemb _ _ rfl rfl ?_
      simp only [RawMem, ConLecheX86.F2.Prove.UwL.kcells_env, ConLecheX86.F2.Prove.UwL.KRestE, freeW]
      rw [← (HS ()).2, ← (HS ()).1]
      exact hm
  rename_i hb1 hb2 hb3 hb4
  rw [hdi] at hb1
  have hresb : y.σ.store.resBit a.hd = true := by rw [← hres, beq_iff_eq]; exact hb1
  have h65 := ult_fE hb4
  have hcap : a.args.length ≤ 65534 := by simp only [BitVec.toNat_ofNat] at h65; omega
  have hovl : y.fe.ovl = [] := by
    refine List.eq_nil_of_length_eq_zero ?_
    rw [henv.ovl_len]
    have := congrArg BitVec.toNat hb2
    have hnle := henv.n_le
    simp only [BitVec.toNat_ofNat, ConLecheX86.Prove.Env.COVL] at this hnle
    omega
  rw [hbx] at hb3
  have hecl := ConLecheX86.Hand.Prove.F7.Infer.LoopTests.lbr_zero16 hok hv0 hb3
  clear hres hb1 hb2 hb3 hb4 h65
  have hcap32 : y.x.img.us.length ≤ 2 ^ 32 := by rw [hok.arena.len]; exact hok.wf2.cap_le
  xstep 1
  rw [hdi, (HW ()).2.1]
  obtain ⟨ub, hub, hubn⟩ : ∃ b : BitVec 64, BitVec.setWidth 64 (BitVec.ofNat 32 us) = b ∧ b.toNat = us := ⟨_, rfl, by rw [BitVec.toNat_setWidth, BitVec.toNat_ofNat]; omega⟩
  rw [hub]
  clear hub
  have hul : ub.toNat + 3 < y.x.img.us.length := by
    have h1 := hok.wf2.top_le
    have h2 := hok.arena.len
    have h3 := hok.top
    rw [hubn]; omega
  obtain ⟨rl2, al2⟩ := hU.pair ub 8 2 rfl (by omega)
  xstep 3
  ·
    rename_i hb
    rw [hubn, (HW ()).2.2] at hb
    have h0 : vs.length = 0 := by
      have := congrArg BitVec.toNat hb
      simp only [BitVec.toNat_ofNat] at this; omega
    xcut (.hc a)
    · refine hback _ rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (rawHead_no3 hv hkp ?_)
      cases hf : y.fe.base.findH y.σ.store nm with
      | none => exact recTy_none hf
      | some c => rw [recTy_eq hf hvl, ite_eq_right fun h => h.1 h0]
    · refine hmemb _ _ rfl rfl ?_
      simp only [RawMem, ConLecheX86.F2.Prove.UwL.kcells_env, ConLecheX86.F2.Prove.UwL.KRestE, freeW]
      rw [← (HS ()).2, ← (HS ()).1]
      exact hm
  rename_i hb
  rw [hubn, (HW ()).2.2] at hb ⊢
  have hpos : 1 ≤ vs.length := by
    refine Nat.pos_of_ne_zero fun h0 => ?_
    rw [h0] at hb; exact absurd hb (by decide)
  clear hb
  xstep 1
  rw [hdi, (HW ()).1]
  obtain ⟨nb, hnb, hnbn⟩ : ∃ b : BitVec 64, BitVec.setWidth 64 (BitVec.ofNat 32 nm) = b ∧ b.toNat = nm := ⟨_, rfl, by rw [BitVec.toNat_setWidth, BitVec.toNat_ofNat]; omega⟩
  rw [hnb]
  clear hnb
  have hnl5 : nb.toNat + 5 < y.x.img.us.length := by rw [hnbn]; exact hnmu
  obtain ⟨hl0, hl1⟩ := ConLecheX86.F2.Prove.UwL.link_found henv hnm
  obtain ⟨rn4, an4⟩ := hU.unit nb 16 4 rfl (by omega)
  xstep 3
  ·
    rename_i hb
    rw [hnbn] at hb
    xcut (.hc a)
    · exact hback _ rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (rawHead_no3 hv hkp (recTy_none (hl0 (by rw [hb]; rfl))))
    · refine hmemb _ _ rfl rfl ?_
      simp only [RawMem, ConLecheX86.F2.Prove.UwL.kcells_env, ConLecheX86.F2.Prove.UwL.KRestE, freeW]
      rw [← (HS ()).2, ← (HS ()).1]
      exact hm
  rename_i hb
  rw [hnbn] at hb ⊢
  obtain ⟨c, hfc, hfv, hcr⟩ := hl1 (fun h0 => by
    have : y.x.img.us.getD (nm + 4) 0#32 = 0#32 := BitVec.eq_of_toNat_eq (by rw [h0]; rfl)
    rw [this] at hb; exact absurd hb (by decide))
  clear hb hl0
  obtain ⟨o, ho⟩ : ∃ o, o = (y.x.img.us.getD (nm + 4) 0#32).toNat := ⟨_, rfl⟩
  rw [← ho] at hcr
  obtain ⟨ob, hob, hobn⟩ : ∃ b : BitVec 64, BitVec.setWidth 64 (y.x.img.us.getD (nm + 4) 0#32) = b ∧ b.toNat = o := ⟨_, rfl, by rw [BitVec.toNat_setWidth, ← ho]; have := (y.x.img.us.getD (nm + 4) 0#32).isLt; omega⟩
  rw [hob]
  clear hob
  obtain ⟨hcnt, hfitl, hoffl, hnames, ho6⟩ := ConLecheX86.F2.Prove.F5c.CtAt.Facts.crec_lps hcr henv.et_le
  have hewc := henv.ews_cap
  have hebl := henv.eb_geom.2
  have hx2 : ob.toNat + 2 < y.x.env.ews.length := by rw [hobn]; omega
  xstep 3
  obtain ⟨pb, hpb, hpbn⟩ : ∃ b : BitVec 64, BitVec.setWidth 64 (BitVec.setWidth 32 (y.x.env.ews.getD (ob.toNat + 1) 0#64 >>> 32)) = b ∧ b.toNat = nmsAt W y o := by
    refine ⟨_, rfl, ?_⟩
    rw [hobn]
    simp only [nmsAt, ConLecheX86.Prove.Store.fld, BitVec.toNat_setWidth, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
    have : (y.x.env.ews.getD (o + 1) 0#64).toNat / 2 ^ 32 % 2 ^ 32 < 2 ^ 32 := Nat.mod_lt _ (by decide)
    omega
  rw [hpb]
  clear hpb
  have hx3 : pb.toNat < y.x.env.ews.length := by rw [hpbn]; exact hoffl
  have hpb8 : (pb * 8#64).toNat / 8 = pb.toNat := by
    simp only [BitVec.toNat_mul, BitVec.toNat_ofNat]; omega
  have hcv : (BitVec.setWidth 64 (BitVec.setWidth 32 (y.x.env.ews.getD ((pb * 8#64).toNat / 8) 0#64))).toNat = c.cv.lps.length := by
    have h0 : ConLecheX86.Prove.Env.u32At y.x.env.ews (nmsAt W y o) 0 = c.cv.lps.length := hcnt
    have h1 : ConLecheX86.Prove.Env.u32At y.x.env.ews (nmsAt W y o) 0 = (y.x.env.ews.getD (nmsAt W y o) 0#64).toNat % 2 ^ 32 := by
      simp only [ConLecheX86.Prove.Env.u32At, Nat.zero_div, Nat.add_zero, Nat.zero_mod, Nat.mul_zero, ConLecheX86.Prove.Store.fld, Nat.pow_zero, Nat.div_one]
      rfl
    rw [hpb8, hpbn, BitVec.toNat_setWidth, BitVec.toNat_setWidth, ← h1, h0]
    exact Nat.mod_eq_of_lt (by rw [← h0, h1]; omega)
  xstep 4
  ·
    rename_i hb
    xcut (.hc a)
    · refine hback _ rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (rawHead_no3 hv hkp ?_)
      rw [recTy_eq hfc hvl, ite_eq_right]
      rintro ⟨-, h1, -⟩
      refine absurd (beq_iff_eq.2 (BitVec.eq_of_toNat_eq ?_)) (by rw [hb]; decide)
      rw [hcv, BitVec.toNat_ofNat, h1]; omega
    · refine hmemb _ _ rfl rfl ?_
      simp only [RawMem, ConLecheX86.F2.Prove.UwL.kcells_env, ConLecheX86.F2.Prove.UwL.KRestE, freeW]
      rw [← (HS ()).2, ← (HS ()).1]
      exact hm
  rename_i hb
  have hlen : vs.length = c.cv.lps.length := by
    have := congrArg BitVec.toNat hb
    rw [hcv, BitVec.toNat_ofNat] at this; omega
  clear hb
  obtain ⟨tb, htb, htbn⟩ : ∃ b : BitVec 64, BitVec.setWidth 64 (BitVec.setWidth 32 (y.x.env.ews.getD ((ob * 8#64 + 16#64).toNat / 8) 0#64)) = b ∧
      b.toNat = c.cv.type := by
    refine ⟨_, rfl, ?_⟩
    have hix : (ob * 8#64 + 16#64).toNat / 8 = o + 2 := by
      simp only [BitVec.toNat_add, BitVec.toNat_mul, BitVec.toNat_ofNat, hobn]; omega
    have h0 : ConLecheX86.Prove.Store.fld (y.x.env.ews.getD (o + 2) 0#64) 0 32 = c.cv.type := hcr.2.2.2.1
    have h1 : ConLecheX86.Prove.Store.fld (y.x.env.ews.getD (o + 2) 0#64) 0 32 = (y.x.env.ews.getD (o + 2) 0#64).toNat % 2 ^ 32 := by
      simp only [ConLecheX86.Prove.Store.fld, Nat.pow_zero, Nat.div_one]
    rw [hix, BitVec.toNat_setWidth, BitVec.toNat_setWidth, ← h0, h1]
    omega
  have htyl : LiveE y.σ.store c.cv.type := hrep.2.2.1.types.live hfv
  obtain ⟨tv, htv⟩ := Option.isSome_iff_exists.1 htyl
  have htl : tb.toNat + 2 < y.x.img.us.length := by rw [htbn]; have := (live_facts hok htyl).2.1; omega
  xstep 1
  rw [htb]
  clear htb
  have hlpb := ConLecheX86.F2.Prove.F5c.ILPTop.lp_bit hok (ConLecheX86.Link.decodeE_isSome_of_view hok.wf htv)
  obtain ⟨rt0, at0⟩ := hU.unit0 tb (by omega)
  obtain ⟨rth, ath⟩ := hU.high tb (by omega)
  xstep 4
  ·
    rename_i hb
    rw [htbn] at hb
    rw [hb] at hlpb
    xcut (.hc a)
    · refine hback _ rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (rawHead_no3 hv hkp ?_)
      rw [recTy_eq hfc hvl, ite_eq_right]
      rintro ⟨-, -, h1, -⟩
      rw [h1] at hlpb; exact absurd hlpb (by decide)
    · refine hmemb _ _ rfl rfl ?_
      simp only [RawMem, ConLecheX86.F2.Prove.UwL.kcells_env, ConLecheX86.F2.Prove.UwL.KRestE, freeW]
      rw [← (HS ()).2, ← (HS ()).1]
      exact hm
  ·
    rename_i hb
    rw [htbn] at hb
    have h0 := ConLecheX86.Hand.Prove.F7.Infer.LoopTests.lbr_ne_zero16 hok htv hb
    xcut (.hc a)
    · refine hback _ rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (rawHead_no3 hv hkp ?_)
      rw [recTy_eq hfc hvl, ite_eq_right]
      rintro ⟨-, -, -, h1, -⟩
      exact h0 h1
    · refine hmemb _ _ rfl rfl ?_
      simp only [RawMem, ConLecheX86.F2.Prove.UwL.kcells_env, ConLecheX86.F2.Prove.UwL.KRestE, freeW]
      rw [← (HS ()).2, ← (HS ()).1]
      exact hm
  rename_i hb5 hb6
  rw [htbn] at hb5 hb6
  have hlp : y.σ.store.hasLP c.cv.type = true := by
    rw [hb5] at hlpb
    cases h : y.σ.store.hasLP c.cv.type with
    | true => rfl
    | false => rw [h] at hlpb; exact absurd hlpb (by decide)
  have hcl := ConLecheX86.Hand.Prove.F7.Infer.LoopTests.lbr_zero16 hok htv hb6
  clear hb5 hb6
  xrun hk
  xcut (.ridl a nm us vs c o 0)
  · refine ⟨hR.same W rfl rfl rfl Kept.intro rfl rfl rfl rfl rfl rfl rfl, ⟨hf, he, hv, hvl, hfc, hcr, hlen, hpos, hlp, hcl, hkp, hresb, hovl, hcty, hecl, hcap, htyl⟩,
      htbn, hpos, by first | trivial | rfl, ?_, ?_, ?_, fun i hi => absurd hi (Nat.not_lt_zero i)⟩
    · show (BitVec.ofNat 64 vs.length).toNat = vs.length
      rw [BitVec.toNat_ofNat]; omega
    · show y.x.env.eb + pb * 8#64 + 4#64 = y.x.env.eb + BitVec.ofNat 64 (8 * nmsAt W y o + 4)
      rw [BitVec.add_assoc]; congr 1
      apply BitVec.eq_of_toNat_eq
      simp only [BitVec.toNat_add, BitVec.toNat_mul, BitVec.toNat_ofNat, hpbn]; omega
    · show s.regs.r15.toBitVec + ub * 4#64 + 16#64 = s.regs.r15.toBitVec + BitVec.ofNat 64 (4 * us + 16)
      rw [BitVec.add_assoc]; congr 1
      apply BitVec.eq_of_toNat_eq
      simp only [BitVec.toNat_add, BitVec.toNat_mul, BitVec.toNat_ofNat, hubn]; omega
  · refine hmemb _ _ rfl rfl ?_
    simp only [RawMem, ConLecheX86.F2.Prove.UwL.kcells_env, ConLecheX86.F2.Prove.UwL.KRestE, freeW]
    rw [← (HS ()).2, ← (HS ()).1]
    exact hm
  · show vs.length - 0 + 4 < 2 ^ 33
    omega

end

end ConLecheX86.F2.Prove.F7.Infer.Body.App
