import ConLecheX86.F2.Prove.F7.Pw164Base
import ConLecheX86.F2.Prove.F7.Pw164Facts
import ConLecheX86.Prove.F7.Pw164Base
import ConLecheX86.F2.Prove.F7.Pw164R3b
import ConLecheX86.Prove.Env.FindLemmas
import ConLecheX86.Prove.Env.FactsLemmas
import ConLecheX86.F2.Prove.Env.Base
import ConLecheX86.F2.Prove.Env.Contracts
import ConLecheX86.F2.Prove.Env.Step
import ConLecheX86.F2.Prove.Env.View
import ConLecheX86.F2.Prove.F7.EnvKView
import ConLecheX86.F2.Prove.F7.G7aCode
import ConLecheX86.F2.Prove.F7.G7aSpec
import ConLecheX86.F2.Prove.F7.KArm
import ConLecheX86.F2.Prove.F7.KCall
import ConLecheX86.F2.Prove.F7.KCallX
import ConLecheX86.F2.Prove.F7.KEnv
import ConLecheX86.F2.Prove.F7.KFacts
import ConLecheX86.F2.Prove.F7.KOut
import ConLecheX86.F2.Prove.F7.KWalk
import ConLecheX86.F2.Prove.F7.Knot
import ConLecheX86.F2.Prove.F7.OffCycle
import ConLecheX86.F2.Prove.F7.PropPwLsubSpec
import ConLecheX86.F2.Prove.F7.PropPwM
import ConLecheX86.F2.Prove.Lvl.Zeroness
import ConLecheX86.F2.Model2.Copy1
import ConLecheX86.F2.Store.Store2
import ConLecheX86.F2.Store.Views2
import ConLecheX86.F2.Store.WordsAt2
import ConLecheX86.F2.Prove.Env.FindLemmas
import ConLecheX86.F2.Gen.OpenIf
import ConLecheX86.F2.Store.GivenUnits
import ConLecheX86.F2.Store.GivenWords

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLeche ConLecheX86.Model ConLecheX86.Model.M3c ConLecheX86.Prove.Store ConLecheX86.Prove.Env
open_if_ns ConLecheX86.F2.Prove.Store ConLecheX86.F2.Prove.Env
open_if_ns ConLecheX86.F2.Prove.F7.PropPw

namespace ConLecheX86.F2.Prove.F7.Pw164
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F7 ConLecheX86.Prove.F7.Pw164

open_if_ns ConLecheX86.F2.Prove.F7

/-! ## Small arithmetic and word facts -/

/-- A 32-bit literal zero-extended: its number. -/
theorem zx_ofNat32 {v : Nat} (h : v < 2 ^ 32) : (BitVec.setWidth 64 (BitVec.ofNat 32 v)).toNat = v := by
  simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat]; omega

theorem ofNat_eq_lit {n v c : Nat} (h : BitVec.ofNat n v = BitVec.ofNat n c) (hv : v < 2 ^ n)
    (hc : c < 2 ^ n) : v = c := by
  have := congrArg BitVec.toNat h
  simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hv, Nat.mod_eq_of_lt hc] at this
  exact this

theorem ofNat_ne_lit {n v c : Nat} (h : (BitVec.ofNat n v == BitVec.ofNat n c) = false) (hv : v < 2 ^ n)
    (hc : c < 2 ^ n) : v ≠ c := by
  intro he; subst he; simp at h

/-- A narrow read inside a word: the field `fld`. -/
theorem sw_fld (v : BitVec 64) (k n : Nat) :
    (v >>> k).setWidth n = BitVec.ofNat n (Store.fld v k n) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_setWidth, BitVec.toNat_ushiftRight, BitVec.toNat_ofNat, Store.fld,
    Nat.shiftRight_eq_div_pow]
  rw [Nat.mod_mod]

theorem fldW_lt (v : BitVec 64) (k n : Nat) : Store.fld v k n < 2 ^ n :=
  Nat.mod_lt _ (Nat.two_pow_pos n)

/-- A 32-bit load zero-extended into a 64-bit register: the word's low half. -/
theorem lo32_64 (w : BitVec 64) :
    (BitVec.setWidth 64 (BitVec.setWidth 32 w)).toNat = Store.fld w 0 32 := by
  simp only [BitVec.toNat_setWidth, Store.fld, Nat.pow_zero, Nat.div_one]
  omega

/-- `16(%r15,%r,8)`: the index of word `c + 2`. -/
theorem idx2 {r : BitVec 64} {c : Nat} (hr : r.toNat = c) (hc : c < 2 ^ 32) :
    (r * 8#64 + 16#64).toNat / 8 = c + 2 := by
  simp only [BitVec.toNat_add, BitVec.toNat_mul, hr, BitVec.toNat_ofNat]; omega

theorem bv_of_toNat {r : BitVec 64} {c : Nat} (hr : r.toNat = c) : r = BitVec.ofNat 64 c := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_ofNat, ← hr, Nat.mod_eq_of_lt r.isLt]

theorem toNat_ofNat_of_lt {c : Nat} (hc : c < 2 ^ 64) : (BitVec.ofNat 64 c).toNat = c := by
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hc]

theorem ld_nw {us : List (BitVec 32)} {r : BitVec 64} {w : Nat} (hr : r.toNat = w) :
    (BitVec.setWidth 64 (us.getD (r.toNat + 4) 0#32)).toNat = nw us w := by
  rw [hr]
  show (BitVec.setWidth 64 (us.getD (w + 4) 0)).toNat = (u64At us (w + 4)).toNat / 2 ^ 0 % 2 ^ 32
  rw [Nat.pow_zero, Nat.div_one, u64At_low, BitVec.toNat_setWidth]
  exact Nat.mod_eq_of_lt (Nat.lt_trans (us.getD (w + 4) 0).isLt (by decide))

/-- `movl 16(%rax), %edi` with `rax` a CREC at word `w` of a 64-bit word list:
the low half of word `w + 2`. -/
theorem ld_ews2 {ws : List (BitVec 64)} {r : BitVec 64} {w : Nat} (hr : r.toNat = w) (hw : w < 2 ^ 32) :
    (BitVec.setWidth 64 (BitVec.setWidth 32 (ws.getD ((r * 8#64 + 16#64).toNat / 8) 0#64))).toNat
      = Store.fld (ws.getD (w + 2) 0#64) 0 32 := by
  rw [idx2 hr hw]; exact lo32_64 _

/-! ## Reading a CREC's words and the ENV area -/

theorem rdok_fld [XHost] {a r : BitVec 64} {N o c n : Nat} (hw : WrOK a N)
    (hr : r = a + BitVec.ofNat 64 (8 * o)) (hb : 8 * o + c + n ≤ N) (hN : N < 2 ^ 64) :
    RdOK (r + BitVec.ofNat 64 c) n := by
  refine RdOK.within_wr hw ?_
  have e : r + BitVec.ofNat 64 c - a = BitVec.ofNat 64 (8 * o + c) := by
    rw [hr, BitVec.ofNat_add]; bv_omega
  rw [e, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  omega

theorem rdok_fld0 [XHost] {a r : BitVec 64} {N o n : Nat} (hw : WrOK a N)
    (hr : r = a + BitVec.ofNat 64 (8 * o)) (hb : 8 * o + n ≤ N) (hN : N < 2 ^ 64) : RdOK r n := by
  have := rdok_fld (c := 0) hw hr (by omega) hN
  simpa using this

theorem mul8 (n : Nat) : BitVec.ofNat 64 n * 8#64 = BitVec.ofNat 64 (8 * n) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_mul, BitVec.toNat_ofNat]
  omega

/-- `testl %eax, %eax` was not taken: the 32-bit value read is not zero. -/
theorem nz_of_beq {v : BitVec 32} (h : (v == 0#32) = false) : (BitVec.setWidth 64 v).toNat ≠ 0 := by
  intro h0
  rw [BitVec.toNat_setWidth] at h0
  have hv := v.isLt
  have h1 : v.toNat = 0 := by omega
  have h2 : v = 0#32 := BitVec.eq_of_toNat_eq (by rw [h1]; rfl)
  rw [h2] at h
  exact absurd h (by decide)

/-! ## The store facts of a const and of a proj node -/

/-- A live `const c us` node: `c` is a NAME node, `us` a LEVEL LIST node, both below `2^32`. -/
theorem r3_const_kids {st : Store} (hwf : st.WF) {h c us : Handle}
    (hv : st.viewE? h = some (.const c us)) :
    (∃ v, st.node? c = some (.n v)) ∧ (∃ l, st.viewLs? us = some l) ∧ c < 2 ^ 32 ∧ us < 2 ^ 32 := by
  have hs := ConLecheX86.Link.decodeE_isSome_of_view hwf hv
  rw [ConLecheX86.Link.decodeE_of_view hwf hv] at hs
  simp only at hs
  cases hn : st.decodeN c with
  | none => rw [hn] at hs; exact absurd hs (by simp [opt2])
  | some N =>
    cases hl : st.decodeLs us with
    | none => rw [hn, hl] at hs; exact absurd hs (by simp [opt2])
    | some L =>
      obtain ⟨v, hvn⟩ := FactsOk.isN_of_decodeN hn
      obtain ⟨hl', hsv, -, -⟩ := ConLecheX86.Link.decodeLs_inv hl
      exact ⟨⟨v, hvn⟩, ⟨hl', hsv⟩, (handle_bounds hwf hvn).2,
        (handle_bounds hwf (ConLecheX86.Link.node?_of_viewLs hsv)).2⟩

theorem ls_word {st : Store} {img : StoreImg2} (hok : StoreImgOK2 st img) {h : Handle} {l : List Handle}
    (hn : st.viewLs? h = some l) :
    h + 3 < img.us.length ∧ u64At img.us (h + 2) = BitVec.ofNat 64 l.length ∧ l.length < 2 ^ 32 := by
  have hnode := ConLecheX86.Link.node?_of_viewLs hn
  have hspan := p4_node_span hok hnode
  obtain ⟨ent, he, hen⟩ := node?_eq_some hnode
  have hfit := hok.wf.fits h ent he
  rw [hen] at hfit
  have hlt : l.length < 2 ^ 32 := by simpa [Node.fits] using hfit
  have hf := (hok.arena.node h ent he).2
  rw [hen] at hf
  refine ⟨?_, hf.1, hlt⟩
  have hu : 4 ≤ (Node.ls l).units := by
    simp only [Node.units, Node.small, Bool.false_eq_true, ite_false, Node.words]; omega
  simp only [handle_eq] at hspan ⊢
  omega

/-! ## The model step shared by both arms -/

/-- `headProofPWLH`'s arm run as the cut `.tsp` states it: the bind of `hkM` and `tailP` is `HK`. -/
theorem head_to_tsp {fe : EnvV} {σ : RState} (T : Handle) (md : Mode) :
    ((typeSortPWLH fe T >>= hkM md) >>= tailP) σ = (typeSortPWLH fe T >>= HK md) σ :=
  bind_assoc_run _ _ _

section Region

section
variable [XHost]
/-- The block that calls `env_find`. -/
theorem pwm_slow_at {k : Nat} (hk : XInfixAt ConLecheX86.F2.Prove.F7.PropPw.code k) : XInfixAt b9 (
    k + b0.length + b1.length + b2.length + b3.length + b4.length + b5.length + b6.length + b7.length
    + b8.length) := by
  unfold ConLecheX86.F2.Prove.F7.PropPw.code at hk
  iterate 50 replace hk := X86WP.infix_append_left hk
  exact X86WP.Loop.infix_right_at hk (by simp only [List.length_append, Nat.add_assoc])

/-- The block that reads the constant's record. -/
theorem pwm_found_at {k : Nat} (hk : XInfixAt ConLecheX86.F2.Prove.F7.PropPw.code k) : XInfixAt b15 (
    k + b0.length + b1.length + b2.length + b3.length + b4.length + b5.length + b6.length + b7.length
    + b8.length + b9.length + b10.length + b11.length + b12.length + b13.length + b14.length) := by
  unfold ConLecheX86.F2.Prove.F7.PropPw.code at hk
  iterate 44 replace hk := X86WP.infix_append_left hk
  exact X86WP.Loop.infix_right_at hk (by simp only [List.length_append, Nat.add_assoc])

end

variable [XHost] (W : KView)

set_option maxHeartbeats 4000000 in
/-- **`prop_pw__pwm_miss`**: the inline prefix path of `env_find`, `prop_pw__const_slow` and
`prop_pw__const_found`, after PWM's inline get has found no slot of the head. -/
theorem r_pwmMiss {k : Nat} (hk : XInfixAt ConLecheX86.F2.Prove.F7.PropPw.code k) (nd : Nat) (hnd : 256 ≤ nd)
    (hfd : F2.Prove.Env.envFindC.Meets 0 (Kraken.Labels.label! "env_find"))
    (x : KArgs (ConLecheX86.F2.Prove.F7.KView.withEnv W) HE) (R : SepProp) (ra : Int64) (t : MachineData)
    (h c us : Handle) (φc : Nat) :
    (cuts W nd x t R ra).Region ((propPwC W nd).Outcome 0 x R ra t) (.pwmMiss h c us φc) := by
  xenter hk
  obtain ⟨hhot, hdi, hh32', hv, hinv⟩ := hpre
  obtain ⟨hsp, hdf, hkept, hsaved, h14, h15, hal, hneed, harea, hlim, hφt, hrep, hacc, hφc⟩ := hhot
  obtain ⟨⟨vc, hvc⟩, ⟨lus, hlus⟩, hc32, hus32⟩ := r3_const_kids hrep.1.wf hv
  have hlf := live_facts2 hrep.1 hv
  have hh32 : h < 2 ^ 32 := hlf.2.2.2.2
  have hpk : u64At x.x.img.us (h + 2) = pack c us := hlf.2.1
  have hspan : h + 4 ≤ x.x.img.us.length :=
    viewE_span_w hrep.1 hv (by simp [Node.units, Node.small, Node.words])
  have hcw : c + 5 < x.x.img.us.length := name_word_lt hrep.1 hvc
  obtain ⟨husw, huspk, hus32'⟩ := ls_word hrep.1 hlus
  have hB' : x.B = s.regs.r15.toBitVec := by rw [hsaved.2.2.2.2.2, h15]
  have hS' : x.S = s.regs.r14.toBitVec := by rw [hsaved.2.2.2.2.1, h14]
  have hBw : RdOK x.B (4 * x.x.img.us.length) := hacc.1.2.1
  have hSw : WrOK x.S 4096 := hacc.1.1
  have hhot : Hot W nd x t φc s :=
    ⟨hsp, hdf, hkept, hsaved, h14, h15, hal, hneed, harea, hlim, hφt, hrep, hacc, hφc⟩
  have hB : RdOK s.regs.r15.toBitVec (4 * x.x.img.us.length) := by
    rw [← hB']; exact hBw
  have hSw' : WrOK s.regs.r14.toBitVec 4096 := by rw [← hS']; exact hSw
  have hS8 : RdOK (s.regs.r14.toBitVec + 1248#64) 8 :=
    rdok_fld0 (o := 156) (n := 8) hSw' rfl (by omega) (by omega)
  have hcxv : (BitVec.setWidth 64 (x.x.img.us.getD (s.regs.rdi.toBitVec.toNat + 2) 0#32)).toNat = c :=
    ldPkLoU hdi hpk hc32 hus32
  have hsi : (BitVec.setWidth 64 (x.x.img.us.getD (s.regs.rdi.toBitVec.toNat + 3) 0#32)).toNat = us :=
    ldPkHiU hdi hpk hc32 hus32
  have hc64 : (BitVec.ofNat 64 c).toNat = c := toNat_ofNat_of_lt (by omega)
  have hus64 : (BitVec.ofNat 64 us).toNat = us := toNat_ofNat_of_lt (by omega)
  simp only [Handle] at hdi hh32 hspan hcw husw hc32 hus32
  have hdlt2 : s.regs.rdi.toBitVec.toNat + 2 < x.x.img.us.length := by omega
  have hdlt3 : s.regs.rdi.toBitVec.toNat + 3 < x.x.img.us.length := by omega
  have hcw4 : (BitVec.ofNat 64 c).toNat + 4 < x.x.img.us.length := by omega
  have hlsb : (BitVec.ofNat 64 us).toNat + 2 + 1 < x.x.img.us.length := by omega
  simp only [HotMem, KCells, KnotWords, LimitCell, ConLecheX86.Prove.F7.FuelCell, TowerCell, StoreCells2]
  rw [show (ConLecheX86.F2.Prove.F7.KView.withEnv W).envCells x.S x.B x.x.env = EnvCells x.S x.x.env from rfl]
  simp only [EnvCells]
  simp only [hS', hB']
  xnorm
  refine ConLecheX86.F2.Store.Given.wpS_units (B := s.regs.r15.toBitVec) (us := x.x.img.us) (by xent) hB (fun hU => ?_)
  obtain ⟨rd2, ra2⟩ := hU.unit s.regs.rdi.toBitVec 8 2 rfl hdlt2
  obtain ⟨rd4, ra4⟩ := hU.unit (BitVec.setWidth 64 (x.x.img.us.getD (s.regs.rdi.toBitVec.toNat + 2) 0#32)) 16 4 rfl (by rw [hcxv]; omega)
  xstep 5
  all_goals (try rw [bv_of_toNat (ld_nw hcxv)])
  all_goals (try rw [bv_of_toNat hcxv])
  ·
    refine X86WP.Loop.exit_goto_at (pwm_slow_at hk) (X86WP.Loop.label_head (pwm_slow_at hk) rfl) rfl ?_
    xstep 1
    exact r_constSlow W hk nd hnd hfd x R ra t h c us φc _ (by exact hhot) (by exact hdi) hh32' hv hinv
      (by rfl)
      (fun m hm => SepProp.Satisfies.mono (by
        simp only [HotMem, KCells, KnotWords, LimitCell, ConLecheX86.Prove.F7.FuelCell, TowerCell, StoreCells2]
        rw [show (ConLecheX86.F2.Prove.F7.KView.withEnv W).envCells x.S x.B x.x.env = EnvCells x.S x.x.env from rfl]
        simp only [EnvCells, hS', hB']
        xent) hm)
  ·
    have hzb : (x.x.img.us.getD ((BitVec.setWidth 64
        (x.x.img.us.getD (s.regs.rdi.toBitVec.toNat + 2) 0#32)).toNat + 4) 0#32 == 0#32) = false := by
      first
      | assumption
      | (have h' : (BitVec.setWidth 32 (BitVec.setWidth 64 (x.x.img.us.getD ((BitVec.setWidth 64
            (x.x.img.us.getD (s.regs.rdi.toBitVec.toNat + 2) 0#32)).toNat + 4) 0#32)) == 0#32) = false := by
           assumption
         rwa [sw32_64] at h')
    have hnz : nw x.x.img.us c ≠ 0 := by rw [← ld_nw hcxv]; exact nz_of_beq hzb
    obtain ⟨cvF2, hfind, hcrec⟩ := findV_P hrep.2.2.1.rep hvc hnz
    have hews : WrOK x.x.env.eb (8 * x.x.env.ews.length) := hacc.2.2.1.1
    have hetle : x.x.env.et ≤ x.x.env.ews.length := hrep.2.2.1.rep.et_le
    have hgeom : x.x.env.eb.toNat + 8 * x.x.env.ews.length ≤ 2 ^ 64 := hrep.2.2.1.rep.eb_geom.2
    have hgpos : 0 < x.x.env.eb.toNat := hrep.2.2.1.rep.eb_geom.1
    have hb6 : nw x.x.img.us c + 6 ≤ x.x.env.et := hcrec.1
    have hR : x.x.env.eb + BitVec.ofNat 64 (nw x.x.img.us c) * 8#64
        = x.x.env.eb + BitVec.ofNat 64 (8 * nw x.x.img.us c) := by rw [mul8]
    have hlist : ListAt x.x.env.ews x.x.env.et
        (Store.fld (x.x.env.ews.getD (nw x.x.img.us c + 1) 0#64) 32 32) cvF2.cv.lps := hcrec.2.2.1
    have hpo : Store.fld (x.x.env.ews.getD (nw x.x.img.us c + 1) 0#64) 32 32
        < x.x.env.ews.length := by
      have h1 := hlist.1
      simp only [listWords] at h1
      omega
    have hpo64 : (BitVec.ofNat 64 (Store.fld (x.x.env.ews.getD (nw x.x.img.us c + 1) 0#64) 32 32)).toNat
        = Store.fld (x.x.env.ews.getD (nw x.x.img.us c + 1) 0#64) 32 32 :=
      toNat_ofNat_of_lt (by have := fldW_lt (x.x.env.ews.getD (nw x.x.img.us c + 1) 0#64) 32 32; omega)
    have hR2 : x.x.env.eb
        + BitVec.ofNat 64 (Store.fld (x.x.env.ews.getD (nw x.x.img.us c + 1) 0#64) 32 32) * 8#64
          = x.x.env.eb + BitVec.ofNat 64
            (8 * Store.fld (x.x.env.ews.getD (nw x.x.img.us c + 1) 0#64) 32 32) := by rw [mul8]
    have hrd1 : RdOK (x.x.env.eb + BitVec.ofNat 64 (nw x.x.img.us c) * 8#64 + 12#64) 4 := by
      rw [hR]; exact rdok_fld (c := 12) (n := 4) hews rfl (by omega) (by omega)
    have hrd3 : RdOK (x.x.env.eb + BitVec.ofNat 64 (nw x.x.img.us c) * 8#64 + 16#64) 4 := by
      rw [hR]; exact rdok_fld (c := 16) (n := 4) hews rfl (by omega) (by omega)
    have hrd2 : RdOK (x.x.env.eb
        + BitVec.ofNat 64 (Store.fld (x.x.env.ews.getD (nw x.x.img.us c + 1) 0#64) 32 32) * 8#64) 4 :=
      rdok_fld0 (n := 4) hews hR2 (by omega) (by omega)
    have hlpsn : Store.fld (x.x.env.ews.getD
        (Store.fld (x.x.env.ews.getD (nw x.x.img.us c + 1) 0#64) 32 32) 0#64) 0 32
          = cvF2.cv.lps.length := by simpa [u32At] using hlist.2.1
    have hlsn : x.σ.store.lsLen? us = some lus.length := by simp [Store.lsLen?, hlus]
    have hlpsl : cvF2.cv.lps.length < 2 ^ 32 := hlpsn ▸ fldW_lt _ _ _
    have hnwlt : nw x.x.img.us c < 2 ^ 32 := by
      simp only [ConLecheX86.F2.Prove.Env.nw]; exact fldW_lt _ _ _
    have hnw64 : (BitVec.ofNat 64 (nw x.x.img.us c)).toNat = nw x.x.img.us c :=
      toNat_ofNat_of_lt (by omega)
    xstep 2
    refine X86WP.Loop.nil_goto_at (pwm_found_at hk) rfl ?_
    have e1 : (x.x.env.eb + BitVec.ofNat 64 (nw x.x.img.us c) * 8#64 + 12#64 - x.x.env.eb).toNat = 8 * (nw x.x.img.us c + 1) + 4 := by
      rw [BitVec.add_assoc, X86WP.bv_add_sub_cancel_left, BitVec.toNat_add, BitVec.toNat_mul, hnw64, BitVec.toNat_ofNat,
        BitVec.toNat_ofNat]; omega
    have e2 : (x.x.env.eb + BitVec.ofNat 64 (Store.fld (x.x.env.ews.getD (nw x.x.img.us c + 1) 0#64) 32 32) * 8#64 - x.x.env.eb).toNat
        = 8 * Store.fld (x.x.env.ews.getD (nw x.x.img.us c + 1) 0#64) 32 32 := by
      rw [X86WP.bv_add_sub_cancel_left, BitVec.toNat_mul, hpo64, BitVec.toNat_ofNat]; omega
    have e3 : (x.x.env.eb + BitVec.ofNat 64 (nw x.x.img.us c) * 8#64 + 16#64 - x.x.env.eb).toNat = 8 * (nw x.x.img.us c + 2) := by
      rw [BitVec.add_assoc, X86WP.bv_add_sub_cancel_left, BitVec.toNat_add, BitVec.toNat_mul, hnw64, BitVec.toNat_ofNat,
        BitVec.toNat_ofNat]; omega
    refine ConLecheX86.F2.Store.Given.wpS_rd (w := .W32) (ea := x.x.env.eb + BitVec.ofNat 64 (nw x.x.img.us c) * 8#64 + 12#64)
      (v := BitVec.ofNat 32 (Store.fld (x.x.env.ews.getD (nw x.x.img.us c + 1) 0#64) 32 32))
      (by rw [← sw_fld]; exact ConLecheX86.F2.Store.Given.wd_hi (a := x.x.env.eb) (ws := x.x.env.ews) (by xent) e1 (by omega)) (fun rd1 => ?_)
    xstep 2
    rw [bv_of_toNat (zx_ofNat32 (fldW_lt _ _ _))]
    refine ConLecheX86.F2.Store.Given.wpS_rd (w := .W32) (ea := x.x.env.eb + BitVec.ofNat 64 (Store.fld (x.x.env.ews.getD (nw x.x.img.us c + 1) 0#64) 32 32) * 8#64)
      (v := BitVec.setWidth 32 (x.x.env.ews.getD
        (BitVec.toNat (BitVec.ofNat 64 (Store.fld (x.x.env.ews.getD (nw x.x.img.us c + 1) 0#64) 32 32) * 8#64) / 8) 0#64))
      (by rw [ConLecheX86.Prove.F5.Spine.idx0 hpo64 (fldW_lt _ _ _)]
          exact ConLecheX86.F2.Store.Given.wd_lo (a := x.x.env.eb) (ws := x.x.env.ews) (by xent) e2 hpo) (fun rd2 => ?_)
    refine ConLecheX86.F2.Store.Given.wpS_rd (w := .W32) (ea := x.x.env.eb + BitVec.ofNat 64 (nw x.x.img.us c) * 8#64 + 16#64)
      (v := BitVec.setWidth 32 (x.x.env.ews.getD ((BitVec.ofNat 64 (nw x.x.img.us c) * 8#64 + 16#64).toNat / 8) 0#64))
      (by rw [idx2 hnw64 hnwlt]; exact ConLecheX86.F2.Store.Given.wd_lo (a := x.x.env.eb) (ws := x.x.env.ews) (by xent) e3 (by omega)) (fun rd3 => ?_)
    obtain ⟨rd5, ra5⟩ := hU.unit s.regs.rdi.toBitVec 12 3 rfl hdlt3
    obtain ⟨rd6, ra6⟩ := hU.pair (BitVec.setWidth 64 (x.x.img.us.getD (s.regs.rdi.toBitVec.toNat + 3) 0#32)) 8 2 rfl (by rw [hsi]; omega)
    have hr8 : (BitVec.setWidth 64 (BitVec.setWidth 32 s.regs.rdi.toBitVec)).toNat = h := by
      simp only [BitVec.toNat_setWidth, hdi]; omega
    have hrunk : M3c.proofPWLHF2 x.fe h x.σ = M3c.proofPWLHF2 x.fe x.a.e x.σ := (run_const hv).trans hinv.symm
    xrun hk
    case ht =>
      have hne0 : (BitVec.setWidth 64 (BitVec.setWidth 32 (x.x.env.ews.getD
          (BitVec.toNat (BitVec.ofNat 64 (Store.fld (x.x.env.ews.getD (nw x.x.img.us c + 1) 0#64) 32 32) * 8#64)
            / 8) 0#64))
            == u64At x.x.img.us ((BitVec.setWidth 64 (x.x.img.us.getD (s.regs.rdi.toBitVec.toNat + 3) 0#32)).toNat
              + 2)) = false := by
        assumption
      rw [ConLecheX86.Prove.F5.Spine.idx0 hpo64 (fldW_lt _ _ _), bv_of_toNat (lo32_64 _), hsi, huspk, hlpsn]
        at hne0
      have hne : lus.length ≠ cvF2.cv.lps.length :=
        fun he => (ofNat_ne_lit hne0 (by omega) (by omega)) he.symm
      xcut (.r0 φc)
      · exact ⟨⟨hhot, hinv.trans ((bind_run (hp_const_len hv hfind hlsn hne)).trans tailP_none)⟩,
          key_of_run hr8 hh32 hv hrunk⟩
      ·
        refine SepProp.Satisfies.mono ?_ (by assumption)
        simp only [HotMem, KCells, StoreCells2, KnotWords, LimitCell, ConLecheX86.Prove.F7.FuelCell, TowerCell,
          emp_sepConj]
        rw [show (ConLecheX86.F2.Prove.F7.KView.withEnv W).envCells x.S x.B x.x.env = EnvCells x.S x.x.env from rfl]
        simp only [EnvCells, hS', hB']
        xent
      · simp only [ph]; omega
    have heq0 : BitVec.setWidth 64 (BitVec.setWidth 32 (x.x.env.ews.getD
        (BitVec.toNat (BitVec.ofNat 64 (Store.fld (x.x.env.ews.getD (nw x.x.img.us c + 1) 0#64) 32 32) * 8#64)
          / 8) 0#64))
          = u64At x.x.img.us ((BitVec.setWidth 64 (x.x.img.us.getD (s.regs.rdi.toBitVec.toNat + 3) 0#32)).toNat
            + 2) := by
      assumption
    rw [ConLecheX86.Prove.F5.Spine.idx0 hpo64 (fldW_lt _ _ _), bv_of_toNat (lo32_64 _), hsi, huspk, hlpsn]
      at heq0
    have heqn : cvF2.cv.lps.length = lus.length := ofNat_eq_lit heq0 (by omega) (by omega)
    have hlsn' : x.σ.store.lsLen? us = some cvF2.cv.lps.length := by rw [heqn]; exact hlsn
    have htyv : (BitVec.setWidth 64 (BitVec.setWidth 32 (x.x.env.ews.getD
        ((BitVec.ofNat 64 (nw x.x.img.us c) * 8#64 + 16#64).toNat / 8) 0#64))).toNat
          = cvF2.cv.type := by
      rw [ld_ews2 hnw64 hnwlt]; exact hcrec.2.2.2.1
    have htylt : cvF2.cv.type < 2 ^ 32 := hcrec.2.2.2.1 ▸ fldW_lt _ _ _
    simp only [Handle] at htylt
    have hr8 : (BitVec.setWidth 64 (BitVec.setWidth 32 s.regs.rdi.toBitVec)).toNat = h := by
      simp only [BitVec.toNat_setWidth, hdi]; omega
    have hrunk : M3c.proofPWLHF2 x.fe h x.σ = M3c.proofPWLHF2 x.fe x.a.e x.σ := (run_const hv).trans hinv.symm
    have hlive : LiveE x.σ.store cvF2.cv.type := hrep.2.2.1.types.live hfind
    xcut (.tsp cvF2.cv.type (.outer cvF2.cv.lps us) φc)
    · exact ⟨⟨hsp, hdf, hkept, hsaved, h14, h15, hal, hneed, harea, hlim, hφt, hrep, hacc, hφc⟩,
        htyv, hlive,
        ⟨h, hr8, ⟨c, cvF2, Nat.le_of_succ_le hlf.2.2.1, hh32, hv, ⟨vc, hvc⟩, hfind, rfl, lus, hlus, heqn⟩, hrunk⟩,
        hinv.trans ((bind_congr (hp_const hv hfind hlsn')).trans (head_to_tsp _ _))⟩
    · refine SepProp.Satisfies.mono ?_ (by assumption)
      simp only [HotMem, KCells, StoreCells2, KnotWords, LimitCell, ConLecheX86.Prove.F7.FuelCell, TowerCell,
        emp_sepConj]
      rw [show (ConLecheX86.F2.Prove.F7.KView.withEnv W).envCells x.S x.B x.x.env = EnvCells x.S x.x.env from rfl]
      simp only [EnvCells, hS', hB']
      xent
    · simp only [ph]; omega

end Region

end ConLecheX86.F2.Prove.F7.Pw164
