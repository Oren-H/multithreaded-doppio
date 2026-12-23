import ConLecheX86.F2.Prove.Env.ArenaCalls
import ConLecheX86.F2.Prove.Env.LitTableTest

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Prove.Store
open_if_ns ConLecheX86.Prove.Env
open_if_ns ConLecheX86.F2.Prove.Env
open ConLecheX86.Prove.Exit (GiveUpAt GiveUp)
open ConLecheX86.Prove.F9.PinsB (LimitCell HCells cSlack resB)
open ConLecheX86.F2.Prove.F9.PinsC.NatShape (off3 crec_fields)
open ConLecheX86.F2.Prove.F11.G0.PiResult (node_facts tag_byte)

namespace ConLecheX86.F2.Prove.Env.Tests

/-- The type of the constant stored at `T` is a term of the store. -/
def TypeOK (st : Store) (V : EnvV) (T : Handle) : Prop :=
  ∀ c, V.findV st T = some c → (st.viewE? c.cv.type).isSome

/-- The argument of `type_valued`. -/
def sigTV : ESig Handle where
  regs x T t := t.regs.rdi.toBitVec.toNat % 2 ^ 32 = T ∧ (∃ v, x.st.node? T = some (.n v)) ∧ TypeOK x.st x.V T
  need := 16

theorem typeValuedM_none {st : Store} {V : EnvV} {T : Handle} (h : V.findV st T = none) :
    typeValuedM st V T = false := by unfold typeValuedM; rw [h]

theorem typeValuedM_kind {st : Store} {V : EnvV} {T : Handle} {c : CInfoH} (h : V.findV st T = some c)
    (hk : ckOf c ≠ 4) : typeValuedM st V T = false := by
  unfold typeValuedM; rw [h]
  cases c <;> first | rfl | exact absurd rfl hk

theorem typeValuedM_ind {st : Store} {V : EnvV} {T : Handle} {c : CInfoH} (h : V.findV st T = some c)
    (hk : ckOf c = 4) : typeValuedM st V T =
      match st.viewE? (piResM st c.cv.type) with
      | some (.sort u) => match st.decodeL u with
        | some l => !l.isAlwaysZero
        | none => false
      | _ => false := by
  unfold typeValuedM; rw [h]
  cases c <;> first | rfl | exact absurd hk (by simp [ckOf])

/-- The level of a sort node of a well-formed store. -/
theorem sort_level {st : Store} (hwf : st.WF) {h u : Handle} (hv : st.viewE? h = some (.sort u)) :
    ∃ l, u < h ∧ st.decodeL u = some l := by
  have hd := ConLecheX86.Link.decodeE_isSome_of_view hwf hv
  rw [Store.decodeE.eq_def, hv] at hd
  simp only at hd
  have hb : (below h u (st.decodeL u)).isSome = true := by simpa using hd
  obtain ⟨h1, h2⟩ := ConLecheX86.Link.below_of_isSome hb
  rw [h2] at hb
  obtain ⟨l, hl⟩ := Option.isSome_iff_exists.mp hb
  exact ⟨l, h1, hl⟩

theorem ofNat32_mod {u : Nat} (h : u < 2 ^ 32) : (BitVec.setWidth 64 (BitVec.ofNat 32 u)).toNat % 2 ^ 32 = u := by
  simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat]; omega

/-- A tag byte compare. -/
theorem tag_cmp {w : BitVec 32} {n c : Nat} (hw : w.toNat % 256 = n) (hc : c < 256) :
    (BitVec.setWidth 8 w = BitVec.ofNat 8 c) ↔ n = c := by
  rw [← BitVec.toNat_inj, tag_byte, hw, BitVec.toNat_ofNat]
  omega

variable [XHost]

/-- **The contract of `type_valued`.** -/
def typeValuedC : Contract (EArgs Handle) := eC sigTV (fun x T => typeValuedM x.st x.V T)

def tv0 : Program := ⸨prog|
type_valued:
    subq $8, %rsp
    movl %edi, %edi
    callq env_find
    testq %rax, %rax
    je type_valued__no
    cmpb $4, 0(%rax)
    jne type_valued__no
    movl 16(%rax), %edi
    callq ib_pi_result
    cmpb $3, 0(%r15,%rax,4)
    jne type_valued__no
    movl 8(%r15,%rax,4), %edi
    callq lvl_zeroness
    cmpl $1, %eax
    je type_valued__no
    movl $1, %eax
    addq $8, %rsp
    retq⸩

def tv1 : Program := ⸨prog|
type_valued__no:
    xorl %eax, %eax
    addq $8, %rsp
    retq⸩

def codeTV : Program := tv0 ++ tv1

open Tbl

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
theorem r_tv {k : Nat} (hk : XInfixAt codeTV k)
    (hef : ConLecheX86.F2.Prove.Env.envFindC.Meets 0 (Kraken.Labels.label! "env_find"))
    (hpi : (@ConLecheX86.F2.Prove.F11.G0.piResultC _ Store storeCtx).Meets 0 (Kraken.Labels.label! "ib_pi_result"))
    (hz : ConLecheX86.F2.Prove.Lvl.Zeroness.zC.Meets 0 (Kraken.Labels.label! "lvl_zeroness"))
    (x : EArgs Handle) (R : SepProp) (ra : Int64) (t : MachineData) (hx : Ent sigTV x t) :
    (cuts1 "type_valued" typeValuedC x R ra t).Region (typeValuedC.Outcome 0 x R ra t) .entry := by
  xenter hk
  subst hpre
  obtain ⟨hal, hdf, ⟨hdi, hT, hty⟩, hrep, hroom, hacc, harea⟩ := hx
  have hroom16 : x.x.lo.toNat + 16 ≤ s.regs.rsp.toBitVec.toNat := hroom
  obtain ⟨hsr, hsw⟩ := harea.guard (slack := 0) (by omega)
  have hr0 : RdOK s.regs.rsp.toBitVec 8 := by simpa using hsr
  have hE : ∀ a' s', GiveUpAt s.noMem a' s'.noMem → s'.dmem ⊨ anyHeap ∗ R →
      Runs a' s' ((cuts1 "type_valued" typeValuedC x R ra s).Tgt (typeValuedC.Outcome 0 x R ra s) 0) :=
    fun a' s' h hm => Runs.done (Or.inl (giveup_eC h hm))
  refine wpS_wk (body_of_entry (sig := sigTV) (c := x) (t := s) (by omega)) ?_
  xrun hk
  refine call_find hef X86WP.tgt_label (Entails.refl _) rfl rfl rfl hdf ⟨rfl, rfl, rfl, rfl⟩ hal hrep (Nat.le_refl _)
    hroom16 hacc harea (n := x.a) ?_ hT hE ?_
  · rw [← hdi]
    show (BitVec.setWidth 64 (BitVec.setWidth 32 s.regs.rdi.toBitVec)).toNat = s.regs.rdi.toBitVec.toNat % 2 ^ 32
    simp only [BitVec.toNat_setWidth]; omega
  intro s1 f1 hf1 hres h1di h19 h110 h111
  clear h1di h19 h110 h111
  have fin : ∀ {st : MachineData} {b : Bool} {f' : Nat}, f' ≤ x.x.f → st.regs.rsp.toBitVec = s.regs.rsp.toBitVec + 8#64 →
      st.df = false → Kraken.X64.SysV.SavedRegs s st → typeValuedM x.x.st x.x.V x.a = b → resB b st →
      st.dmem ⊨ Body x.x R ra s f' → typeValuedC.Outcome 0 x R ra s ⟨st, ra⟩ := by
    intro st b f' h1 h2 h3 h4 h5 h6 h7
    exact ret_eC (by omega) h2 h3 h4 ⟨rfl, rfl, rfl, rfl⟩ h1 (by show resB (typeValuedM x.x.st x.x.V x.a) st; rw [h5]; exact h6) h7
  cases hfv : x.x.V.findV x.x.st x.a with
  | none =>
    rw [hfv] at hres
    obtain ⟨hax, -⟩ := hres
    unfold Body
    xrun hk
    refine exit_end fun m hm => ?_
    refine fin hf1 rfl rfl ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ (typeValuedM_none hfv) rfl hm
  | some c =>
    rw [hfv] at hres
    obtain ⟨a, ws, lim, o, Rest, hcells, hdx1, hax, hc, hlim, hpos, hgeo, -, hwE⟩ :=
      crecAt_area (S := s.regs.r14.toBitVec) hrep.env hacc.2.1 hres
    have ho6 := hc.1
    have hne0 : s1.regs.rax.toBitVec ≠ 0#64 := by
      intro h0
      have := congrArg BitVec.toNat (hax.symm.trans h0)
      simp only [BitVec.toNat_add, BitVec.toNat_ofNat] at this; omega
    obtain ⟨e0, e2, -⟩ := off3 hax hgeo (Nat.le_trans ho6 hlim)
    have i0 : (s1.regs.rax.toBitVec - a).toNat / 8 = o := by omega
    have i2 : (s1.regs.rax.toBitVec + 16#64 - a).toNat / 8 = o + 2 := by omega
    obtain ⟨fk, ft, -, -⟩ := crec_fields hc
    have ra0 : RdOK s1.regs.rax.toBitVec 1 := by
      rw [X86WP.eq_add_of_toNat e0]; exact X86WP.RdOK.of_wr (hwE.sub _ 1 (by omega))
    have ra16 : RdOK (s1.regs.rax.toBitVec + 16#64) 4 := by
      rw [X86WP.eq_add_of_toNat e2]; exact X86WP.RdOK.of_wr (hwE.sub _ 4 (by omega))
    have hB : ∀ f', Body x.x R ra s f' = (s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗ memRegion (s.regs.rsp.toBitVec - 8#64) 8 ∗
        ((StoreCells2 s.regs.r15.toBitVec s.regs.r14.toBitVec x.x.img ∗ ((a ↦₆₄* ws) ∗ Rest) ∗
          FuelCell s.regs.r14.toBitVec f' ∗ LimitCell s.regs.r14.toBitVec x.x.lim ∗ HCells s.regs.r14.toBitVec x.x.hs) ∗
          memRegion x.x.lo ((s.regs.rsp.toBitVec - 8#64).toNat - x.x.lo.toNat)) ∗ R := by
      intro f'; unfold Body ECells; rw [hcells]
    rw [hB]
    have hkb : (BitVec.setWidth 8 (ws.getD ((s1.regs.rax.toBitVec - a).toNat / 8) 0#64) = 4#8) ↔ ckOf c = 4 := by
      rw [i0, ← BitVec.toNat_inj, BitVec.toNat_setWidth, ← fk]
      exact Iff.rfl
    xrun hk
    all_goals (try exact absurd ‹s1.regs.rax.toBitVec = 0#64› hne0)
    rotate_left
    ·
      refine exit_end fun m hm => ?_
      refine fin hf1 rfl rfl ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ (typeValuedM_kind hfv ?_) rfl
        (by rw [hB]; exact hm)
      simp only [beq_eq_false_iff_ne, ne_eq, hkb] at *
      assumption
    have hk4 : ckOf c = 4 := hkb.1 ‹_›
    have hte := hty c hfv
    refine call_piRes hpi X86WP.tgt_label (by rw [hB]; exact Entails.refl _) rfl rfl rfl rfl hal hrep
      hroom16 hacc harea (e := c.cv.type) ?_ hte hE ?_
    · show (BitVec.setWidth 64 (BitVec.setWidth 32 (ws.getD ((s1.regs.rax.toBitVec + 16#64 - a).toNat / 8) 0#64))).toNat % 2 ^ 32 = _
      rw [i2, sw_mod]; exact ft
    intro s2 hax2
    obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp (piResM_view hrep.img.wf hte)
    obtain ⟨htag, hfl, h1, h3, h32⟩ := node_facts ⟨hrep.img.wf2, hrep.img.arena⟩ hv
    have hrB : RdOK s.regs.r15.toBitVec (4 * x.x.img.us.length) := RdOK.of_wr hacc.1.arena
    have hax3 : s2.regs.rax.toBitVec.toNat < x.x.img.us.length := by rw [hax2]; exact Nat.lt_of_lt_of_le (by omega) h3
    have hax5 : s2.regs.rax.toBitVec.toNat + 2 < x.x.img.us.length := by rw [hax2]; exact Nat.lt_of_lt_of_le (by omega) h3
    have hts : (BitVec.setWidth 8 (x.x.img.us.getD s2.regs.rax.toBitVec.toNat 0#32) = 3#8) ↔ tagOf (.e v) = 3 := by
      rw [hax2]; exact tag_cmp htag (by decide)
    unfold Body ECells StoreCells2
    xrun hk
    ·
      have ht3 : tagOf (.e v) = 3 := hts.1 ‹_›
      obtain ⟨u, rfl⟩ : ∃ u, v = .sort u := by
        cases v <;> first | exact ⟨_, rfl⟩ | exact absurd ht3 (by simp [tagOf])
      obtain ⟨lv, hul, hu⟩ := sort_level hrep.img.wf hv
      have hw2 : x.x.img.us.getD (piResM x.x.st c.cv.type + 2) 0#32 = BitVec.ofNat 32 u := by
        rw [← ConLecheX86.Prove.Store.WordsU.u64At_lo, show u64At x.x.img.us (piResM x.x.st c.cv.type + 2) = pack u 0 from hfl,
          pack_loU]
      have hu32 : u < 2 ^ 32 := Nat.lt_of_lt_of_le hul (Nat.le_trans (Nat.le_trans (Nat.le_add_right _ 3) h3) h32)
      refine call_zero hz X86WP.tgt_label (by unfold Body ECells StoreCells2; exact Entails.refl _) rfl rfl rfl rfl
        ⟨rfl, rfl, rfl, rfl⟩ hal hrep hroom16 hacc harea (u := u) (lv := lv) ?_ hu hE ?_
      · show (BitVec.setWidth 64 (x.x.img.us.getD (s2.regs.rax.toBitVec.toNat + 2) 0#32)).toNat % 2 ^ 32 = u
        rw [hax2, hw2]; exact ofNat32_mod hu32
      intro s3 hax4
      have hzc : typeValuedM x.x.st x.x.V x.a = !lv.isAlwaysZero := by
        rw [typeValuedM_ind hfv hk4, hv]; simp only; rw [hu]
      have hcl := ConLecheX86.Prove.Lvl.Zeroness.zclass_le lv
      have hz1 : (BitVec.setWidth 32 s3.regs.rax.toBitVec = 1#32) ↔ lv.isAlwaysZero = true := by
        rw [← ConLecheX86.Prove.Lvl.Zeroness.zclass_eq_one_iff, hax4, ← BitVec.toNat_inj]
        simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat]; omega
      unfold Body
      xrun hk
      · refine exit_end fun m hm => ?_
        refine fin hf1 rfl rfl ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ (b := true) ?_ rfl hm
        simp only [beq_eq_false_iff_ne, ne_eq, hz1] at *
        rw [hzc]; simpa using ‹¬ lv.isAlwaysZero = true›
      · refine exit_end fun m hm => ?_
        refine fin hf1 rfl rfl ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ (b := false) ?_ rfl hm
        rw [hzc, hz1.1 ‹_›]; rfl
    · refine exit_end fun m hm => ?_
      refine fin hf1 rfl rfl ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ (b := false) ?_ rfl
        (by unfold Body ECells StoreCells2; exact hm)
      simp only [beq_eq_false_iff_ne, ne_eq, hts] at *
      rw [typeValuedM_ind hfv hk4, hv]
      cases v <;> first | rfl | exact absurd rfl ‹_›

/-- **`type_valued` meets its contract**, given `env_find`'s, `ib_pi_result`'s and `lvl_zeroness`'s. -/
theorem type_valued_test {k : Nat} (hk : XInfixAt codeTV k)
    (hef : ConLecheX86.F2.Prove.Env.envFindC.Meets 0 (Kraken.Labels.label! "env_find"))
    (hpi : (@ConLecheX86.F2.Prove.F11.G0.piResultC _ Store storeCtx).Meets 0 (Kraken.Labels.label! "ib_pi_result"))
    (hz : ConLecheX86.F2.Prove.Lvl.Zeroness.zC.Meets 0 (Kraken.Labels.label! "lvl_zeroness")) :
    typeValuedC.Meets 0 (Kraken.Labels.label! "type_valued") :=
  meets1 fun x R ra t hx => r_tv hk hef hpi hz x R ra t hx

end ConLecheX86.F2.Prove.Env.Tests
