import ConLecheX86.F2.Prove.F7.Pw164R8
import ConLecheX86.F2.Prove.Kept.PwOut
import ConLecheX86.Hand.Kept.PwRunOf
import ConLecheX86.F2.Store.Facts2
import ConLecheX86.F2.Store.GenView2
import ConLecheX86.F2.Prove.Env.Base
import ConLecheX86.Prove.Kept.Tail
import ConLecheX86.F2.Prove.F7.KOut
import ConLecheX86.F2.Prove.F7.Pw164R3
import ConLecheX86.F2.Prove.Kept.PwGuardImg

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open Kraken.X64.SysV (Call Ret SavedRegs)
open ConLeche ConLecheX86.Model ConLecheX86.Model.M3c ConLecheX86.Prove.Store
open_if_ns ConLecheX86.F2.Prove.Store ConLecheX86.F2.Prove.Env
open_if_ns ConLecheX86.F2.Prove.F7.PropPw
open ConLecheX86.F2.Prove.Kept.PwmPut (PwmCells PwmOK pwmPutC)
open ConLecheX86.F2.Prove.Kept.PwOut (OArgs OCells outC OutWF OutPut tagAt u crIx crTy outAfter)

namespace ConLecheX86.F2.Prove.F7.Pw164
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F7 ConLecheX86.Prove.F7.Pw164

open_if_ns ConLecheX86.F2.Prove.F7

/-! ## A tail jump whose caller's post reads the callee's results -/

/-- **An outcome of a tail-called contract is an outcome of the caller's contract**, where the caller's post may
use the callee's result registers (`Tail.outcome_tail` with `hpost` under `c.res`). -/
theorem outcome_tail_res {α β : Type} {c : Contract β} {c' : Contract α} {d : Nat} {x : β} {g : α}
    {F R : SepProp} {ra : Int64} {s t : MachineData} {st : MachineState} (h : c.Outcome d x (F ∗ R) ra s st)
    (hrsp : s.regs.rsp = t.regs.rsp) (hsaved : SavedRegs t s) (hkept : Kept t s)
    (hpost : ∀ s', c.res x s.noMem s' → (c.post x s.noMem s' ∗ F) ⊢ c'.post g t.noMem s')
    (hres : ∀ s', c.res x s.noMem s' → c'.res g t.noMem s')
    (hends : ∀ a s', c.ends x s.noMem a s' → c'.ends g t.noMem a s') :
    c'.Outcome d g R ra t st := by
  rcases h with ⟨hpc, ⟨hrsp', hdf', hsv, hm⟩, hk, hr⟩ | ⟨he, hm⟩
  · left
    refine ⟨hpc, ⟨?_, hdf', ?_, ?_⟩, ?_, hres _ hr⟩
    · rw [hrsp', hrsp]
    · obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hsaved
      obtain ⟨g1, g2, g3, g4, g5, g6⟩ := hsv
      exact ⟨g1.trans h1, g2.trans h2, g3.trans h3, g4.trans h4, g5.trans h5, g6.trans h6⟩
    · rw [hrsp] at hm
      refine Std.ExtHashMap.sep_mono (fun _ h => h) (fun _ h => Std.ExtHashMap.sep_mono (fun _ h => h) (fun _ h =>
        SepProp.Satisfies.mono ?_ h) h) hm
      rw [← SepProp.sepConj_assoc]
      exact SepProp.sepConj_mono_left (hpost _ hr)
    · obtain ⟨k1, k2, k3, k4⟩ := hk
      obtain ⟨j1, j2, j3, j4⟩ := hkept
      exact ⟨k1.trans j1, k2.trans j2, k3.trans j3, k4.trans j4⟩
  · right
    refine ⟨hends _ _ he, SepProp.Satisfies.mono ?_ hm⟩
    rw [← SepProp.sepConj_assoc]
    exact SepProp.sepConj_mono_left (SepProp.entails_anyHeap _)

/-! ## The walk's units: the term nodes -/

/-- The units the walk at `prop_pw__out` may visit: the nodes that decode as terms. -/
def liveE (st : Store) (t : Nat) : Prop := (st.decodeE t).isSome = true

theorem view_of_decodeE {st : Store} {t : Nat} (h : (st.decodeE t).isSome = true) :
    ∃ v, st.viewE? t = some v := by
  cases hv : st.viewE? t with
  | none => rw [Store.decodeE, hv] at h; simp at h
  | some v => exact ⟨v, rfl⟩

theorem pi_body {st : Store} {t ty b : Nat} (hv : st.viewE? t = some (.forallE ty b))
    (hd : (st.decodeE t).isSome = true) : b < t ∧ (st.decodeE b).isSome = true := by
  rw [Store.decodeE, hv] at hd
  simp only at hd
  by_cases h1 : ty < t
  · by_cases h2 : b < t
    · simp only [h1, h2, dite_true] at hd
      refine ⟨h2, ?_⟩
      cases e1 : st.decodeE ty <;> cases e2 : st.decodeE b <;> simp_all [opt2]
    · simp [h1, h2] at hd
  · simp [h1] at hd

theorem app_fn {st : Store} {t f a : Nat} (hv : st.viewE? t = some (.app f a))
    (hd : (st.decodeE t).isSome = true) : f < t ∧ (st.decodeE f).isSome = true := by
  rw [Store.decodeE, hv] at hd
  simp only at hd
  by_cases h1 : f < t
  · by_cases h2 : a < t
    · simp only [h1, h2, dite_true] at hd
      refine ⟨h1, ?_⟩
      cases e1 : st.decodeE f <;> cases e2 : st.decodeE a <;> simp_all [opt2]
    · simp [h1, h2] at hd
  · simp [h1] at hd

theorem tagAt_eq (us : List (BitVec 32)) (t : Nat) : tagAt us t = ConLecheX86.Prove.Store.fld (hdrAt us t) 0 8 := by
  unfold tagAt u ConLecheX86.Prove.Store.fld hdrAt
  rw [show us.getD t 0#32 = us.getD t 0 from rfl, BitVec.toNat_setWidth]
  have := (us.getD t 0).isLt
  omega

theorem u_ofNat {us : List (BitVec 32)} {j n : Nat} (h : us.getD j 0 = BitVec.ofNat 32 n) (hn : n < 2 ^ 32) :
    u us j = n := by
  unfold u
  rw [show us.getD j 0#32 = us.getD j 0 from rfl, h, BitVec.toNat_ofNat]
  exact Nat.mod_eq_of_lt hn

theorem u_pack_lo {us : List (BitVec 32)} {j x y : Nat} (h : u64At us j = pack x y) (hx : x < 2 ^ 32)
    (hy : y < 2 ^ 32) : u us j = x := by
  have hl := u64At_low us j
  rw [h] at hl
  unfold u
  rw [show us.getD j 0#32 = us.getD j 0 from rfl, ← hl]
  unfold pack
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : x + y * 2 ^ 32 < 2 ^ 64), Nat.add_mul_mod_self_right,
    Nat.mod_eq_of_lt hx]

theorem nw_eq_u (us : List (BitVec 32)) (c : Nat) : nw us c = u us (c + 4) := by
  simp only [nw, ConLecheX86.Prove.Store.fld, Nat.pow_zero, Nat.div_one, u]
  exact u64At_low us (c + 4)

theorem crTy_eq (cr : List (BitVec 64)) (o : Nat) :
    crTy cr o = ConLecheX86.Prove.Store.fld (cr.getD (o + 2) 0#64) 0 32 := by
  simp only [crTy, ConLecheX86.Prove.Store.fld, Nat.pow_zero, Nat.div_one]

/-- Arithmetic over `Nat` variables (`omega` reads no hypothesis whose variable is a `Handle`). -/
theorem lt_of_add5 {a n : Nat} (h : a + 5 < n) : a + 4 < n := by omega

/-- **The walk's units at `σ'`'s image** (`OutWF` at `liveE`): every term node is in the arena; a `∀` node's body,
an application's function are smaller term nodes; a const node's name word lies in the arena, and a nonzero one
is a CREC of ENV whose type is a term node. -/
theorem outWF_of {st : Store} {fe : EnvV} {img : StoreImg2} {e : ConLecheX86.Prove.Env.EnvImg}
    (hI : StoreImgOK2 st img) (hE : EnvOKW fe st img e) : OutWF img.us e.ews (liveE st) where
  lt t hl := by
    obtain ⟨v, hv⟩ := view_of_decodeE hl
    have hs := (live_facts2 hI hv).2.2.2.1
    have : 1 ≤ (Node.e v).units := by
      cases v <;> simp [Node.units, Node.small, Node.words] <;> (split <;> omega)
    omega
  pi t hl h7 := by
    obtain ⟨v, hv⟩ := view_of_decodeE hl
    obtain ⟨htag, hf, -, hsp, h32⟩ := live_facts2 hI hv
    rw [tagAt_eq, htag] at h7
    cases v <;> simp only [tagOf] at h7 <;> try omega
    rename_i ty b
    obtain ⟨hlt, hdb⟩ := pi_body hv hl
    have hu : u img.us (t + 2) = b := u_ofNat hf.2 (by omega)
    simp only [Node.units, Node.small, Node.words, ↓reduceIte, Bool.false_eq_true] at hsp
    refine ⟨by omega, by rw [hu]; exact hlt, by rw [hu]; exact hdb⟩
  app t hl h5 := by
    obtain ⟨v, hv⟩ := view_of_decodeE hl
    obtain ⟨htag, hf, -, hsp, h32⟩ := live_facts2 hI hv
    rw [tagAt_eq, htag] at h5
    cases v <;> simp only [tagOf] at h5 <;> try omega
    rename_i f a
    obtain ⟨hlt, hdf⟩ := app_fn hv hl
    have hu : u img.us (t + 1) = f := u_ofNat hf.1 (by omega)
    simp only [Node.units, Node.small, Node.words, ↓reduceIte, Bool.false_eq_true] at hsp
    refine ⟨by omega, by rw [hu]; exact hlt, by rw [hu]; exact hdf⟩
  cnst t hl h4 := by
    obtain ⟨v, hv⟩ := view_of_decodeE hl
    obtain ⟨htag, hf, -, hsp, h32⟩ := live_facts2 hI hv
    rw [tagAt_eq, htag] at h4
    cases v <;> simp only [tagOf] at h4 <;> try omega
    rename_i c us'
    obtain ⟨⟨vc, hvc⟩, -, hc32, hus32⟩ := r3_const_kids hI.wf hv
    have hu : u img.us (t + 2) = c := u_pack_lo hf hc32 hus32
    have hcw : c + 5 < img.us.length := name_word_lt hI hvc
    simp only [Node.units, Node.small, Node.words, ↓reduceIte, Bool.false_eq_true] at hsp
    refine ⟨by omega, by rw [hu]; exact lt_of_add5 hcw, fun hix => ?_⟩
    have hix' : crIx img.us t = nw img.us c := by simp only [crIx, hu, nw_eq_u]
    rw [hix'] at hix ⊢
    obtain ⟨ci, hfind, hcrec⟩ := findV_P hE.rep hvc hix
    have hty : crTy e.ews (nw img.us c) = ci.cv.type := by rw [crTy_eq]; exact hcrec.2.2.2.1
    have hlive : liveE st ci.cv.type := hE.types c ci hfind
    have hle := hE.rep.et_le
    refine ⟨by have := hcrec.1; omega, ?_, by rw [hty]; exact hlive⟩
    rw [hty]
    exact (outWF_lt hI hlive)
where
  outWF_lt {t : Nat} (hI : StoreImgOK2 st img) (hl : liveE st t) : t < img.us.length := by
    obtain ⟨v, hv⟩ := view_of_decodeE hl
    have hs := (live_facts2 hI hv).2.2.2.1
    have : 1 ≤ (Node.e v).units := by
      cases v <;> simp [Node.units, Node.small, Node.words] <;> (split <;> omega)
    omega

/-! ## The region of `prop_pw__out` -/

section Out

variable [XHost] (W : KView)

/-- The state block's store cells but the arena. -/
def StoreRest (S : BitVec 64) (img : StoreImg2) : SepProp :=
  ((S + 72#64) ↦₆₄ BitVec.ofNat 64 img.top) ∗ ((S + 80#64) ↦₆₄ BitVec.ofNat 64 img.limit) ∗
    ((S + 88#64) ↦₆₄ BitVec.ofNat 64 (img.limit - 3)) ∗
    HotCellsApp2 S img.tapp ∗ HotCellsLam2 S img.tlam ∗ HotCellsPi2 S img.tpi

/-- The environment's cells but the CREC area's base word and words. -/
def EnvRest (S : BitVec 64) (e : ConLecheX86.Prove.Env.EnvImg) : SepProp :=
  ((S + 1256#64) ↦₆₄ (e.eb + BitVec.ofNat 64 (8 * e.et))) ∗
    ((S + 1264#64) ↦₆₄ (e.eb + BitVec.ofNat 64 (8 * e.ews.length))) ∗
    ((S + 536#64) ↦₆₄ BitVec.ofNat 64 e.n) ∗ ((S + 544#64) ↦₆₄ (e.rb + BitVec.ofNat 64 (8 * e.rt))) ∗
    ((S + 1392#64) ↦₆₄ e.rb) ∗ ((S + 1400#64) ↦₆₄ e.ob) ∗ ((S + 1448#64) ↦₆₄ e.mb) ∗
    (e.ob ↦₆₄* e.ows) ∗ (e.mb ↦₆₄* e.mws) ∗ (e.rb ↦₆₄* e.rws)

/-- The environment's image of a kept image, at its own type. -/
def envOf (e : (KView.withEnv W).Env) : ConLecheX86.Prove.Env.EnvImg := e

theorem envCells_envOf (S B : BitVec 64) (e : (KView.withEnv W).Env) :
    (KView.withEnv W).envCells S B e = ConLecheX86.Prove.Env.EnvCells S (envOf W e) := rfl

/-- The kept image `x'` with the kept tables' image `P.set` PWM's image `mA`. -/
def keptAfter (P : PwmIn (KView.withEnv W)) (x' : KImg (KView.withEnv W)) (mA : SideImg) :
    KImg (KView.withEnv W) :=
  { x' with kept := P.set x'.kept mA }

/-- `prop_pw__out`'s ghost at the image `x'` of `σ'` and the answer `v`. -/
def oargs (P : PwmIn (KView.withEnv W)) (σ' : RState) (x' : KImg (KView.withEnv W)) (v : Option PropWhen) :
    OArgs :=
  ⟨x'.img.us, (envOf W x'.env).ews, (envOf W x'.env).eb, pwCode v, P.pwm x'.kept, liveE σ'.store⟩

/-- The frame `prop_pw__out` does not touch: the image's other cells, the knot words, the stack area. -/
def OutF (P : PwmIn (KView.withEnv W)) (x : KArgs (KView.withEnv W) HE) (t : MachineData)
    (x' : KImg (KView.withEnv W)) (φ' : Nat) : SepProp :=
  (StoreRest x.S x'.img ∗ (KView.withEnv W).T.cells x.S x'.tv ∗ EnvRest x.S (envOf W x'.env) ∗
      ConLecheX86.Prove.Store.pointsToWords32 (x.S + 8192#64) x'.hs ∗ P.rest x.S x.B x'.kept) ∗
    KnotWords x.S x.lim φ' x.e ∗ emp ∗ memRegion x.lo (t.regs.rsp.toBitVec.toNat - x.lo.toNat)

/-- **The memory at `prop_pw__out` is the return cell, `outC`'s cells and the frame.** -/
theorem outMem_split (P : PwmIn (KView.withEnv W)) (x : KArgs (KView.withEnv W) HE) (R : SepProp) (ra : Int64)
    (t : MachineData) (σ' : RState) (x' : KImg (KView.withEnv W)) (v : Option PropWhen) (φ' : Nat) :
    OutMem W x R ra t x' φ' =
      ((t.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗
        (OCells x.B x.S (oargs W P σ' x' v) (P.pwm x'.kept) ∗ (OutF W P x t x' φ' ∗ R))) := by
  simp only [OutMem, OutF, KCells, StoreCells2, StoreRest, EnvRest, OCells, oargs]
  rw [P.cells, envCells_envOf]
  simp only [ConLecheX86.Prove.Env.EnvCells]
  ac_rfl

/-- **`outC`'s cells after, with the frame, are the kept image with PWM's image after.** -/
theorem outPost_eq (P : PwmIn (KView.withEnv W)) (x : KArgs (KView.withEnv W) HE) (t : MachineData)
    (σ' : RState) (x' : KImg (KView.withEnv W)) (v : Option PropWhen) (φ' : Nat) (mA : SideImg) :
    (OCells x.B x.S (oargs W P σ' x' v) mA ∗ OutF W P x t x' φ') =
      (KCells (KView.withEnv W) x.S x.B (keptAfter W P x' mA) ∗ KnotWords x.S x.lim φ' x.e ∗
        emp ∗ memRegion x.lo (t.regs.rsp.toBitVec.toNat - x.lo.toNat)) := by
  simp only [OutF, KCells, keptAfter, StoreCells2, StoreRest, EnvRest, OCells, oargs]
  rw [P.cells, P.rest_set, P.pwm_set, envCells_envOf]
  simp only [ConLecheX86.Prove.Env.EnvCells]
  ac_rfl

omit [XHost] in
/-- `prop_pw__out`'s blocks inside `prop_pw`'s code. -/
theorem code_out : ConLecheX86.F2.Prove.F7.PropPw.code =
    (b0 ++ b1 ++ b2 ++ b3 ++ b4 ++ b5 ++ b6 ++ b7 ++ b8 ++ b9 ++ b10 ++ b11 ++ b12 ++ b13 ++ b14 ++ b15 ++ b16 ++
      b17 ++ b18 ++ b19 ++ b20 ++ b21 ++ b22 ++ b23 ++ b24 ++ b25 ++ b26 ++ b27 ++ b28 ++ b29 ++ b30 ++ b31 ++
      b32 ++ b33 ++ b34 ++ b35 ++ b36 ++ b37 ++ b38 ++ b39 ++ b40 ++ b41 ++ b42 ++ b43 ++ b44 ++ b45 ++ b46 ++
      b47 ++ b48 ++ b49 ++ b50 ++ b51 ++ b52) ++ ConLecheX86.F2.Prove.Kept.PwOut.ocode := by
  simp only [ConLecheX86.F2.Prove.F7.PropPw.code, ConLecheX86.F2.Prove.Kept.PwOut.ocode, List.append_assoc]
  rfl

theorem infix_out {k : Nat} (hk : XInfixAt ConLecheX86.F2.Prove.F7.PropPw.code k) :
    ∃ k', XInfixAt ConLecheX86.F2.Prove.Kept.PwOut.ocode k' := by
  rw [code_out] at hk
  exact ⟨_, hk.append_right⟩

omit [XHost] in
theorem pwCode_le (v : Option PropWhen) : pwCode v ≤ 2 := by
  cases v with
  | none => exact Nat.zero_le _
  | some pw => simp only [pwCode]; split <;> omega

omit [XHost] in
theorem same_sidePut (m : SideImg) (h v : Nat) :
    ConLecheX86.Hand.Kept.FrPwm.Same m (ConLecheX86.F2.Prove.Kept.sidePut m h v) := by
  unfold ConLecheX86.F2.Prove.Kept.sidePut
  split
  · exact ⟨rfl, rfl, rfl, (List.length_set ..).symm⟩
  · split
    · exact ⟨rfl, rfl, rfl, (List.length_set ..).symm⟩
    · exact ConLecheX86.Hand.Kept.FrPwm.Same.refl _

omit [XHost] in
/-- PWM's image after `prop_pw__out` has PWM's place and size. -/
theorem same_outAfter (y : OArgs) (h : Nat) : ConLecheX86.Hand.Kept.FrPwm.Same y.m (outAfter y h) := by
  unfold outAfter
  split
  · dsimp only [ConLecheX86.F2.Prove.Kept.PwmPut.mAfter]
    split
    · exact ConLecheX86.Hand.Kept.FrPwm.Same.refl _
    · exact same_sidePut _ _ _
  · exact ConLecheX86.Hand.Kept.FrPwm.Same.refl _

omit [XHost] in
/-- **PWM's clause after `prop_pw__out`**, in its three cases: the rule fails (no put), the key's `F_NRES` bit is set
(no put), the put of a valid slot. A skipped put leaves the slots as they were, so the clause holds of them as
before. -/
theorem ok_outAfter {fe : EnvV} {σ : RState} {y : OArgs} {h : Nat} (hok : ConLecheX86.Hand.Kept.FrPwm.OK fe σ y.m)
    (hrun : OutPut y.us y.cr h → ConLecheX86.F2.Prove.Kept.nres y.us h = false →
      ConLecheX86.Hand.Kept.PwRun.PwRun fe σ h y.v)
    (hh : h < 2 ^ 32) (hv : y.v < 2 ^ 32) : ConLecheX86.Hand.Kept.FrPwm.OK fe σ (outAfter y h) := by
  unfold outAfter
  split
  · rename_i hput
    dsimp only [ConLecheX86.F2.Prove.Kept.PwmPut.mAfter]
    split
    · exact hok
    · rename_i hn
      exact ConLecheX86.Hand.Kept.FrPwm.OK.put hok (hrun hput (by simpa using hn)) hput.1 hh hv
  · exact hok

set_option maxHeartbeats 4000000 in
/-- **`prop_pw__out`**: the put of the answer into PWM (`PwOut.out_meets`, entered by a jump), then the return.
The kept image after holds PWM's image after: unchanged, or with the slot of the key, valid at `σ'` and every
later state by `pwRun_of_run`. -/
theorem r_out {k : Nat} (hk : XInfixAt ConLecheX86.F2.Prove.F7.PropPw.code k) (nd : Nat)
    (P : PwmIn (KView.withEnv W)) (hpp : pwmPutC.Meets 0 (Kraken.Labels.label! "pwm_put"))
    (x : KArgs (KView.withEnv W) HE) (R : SepProp) (ra : Int64) (t : MachineData)
    (v : Option PropWhen) (σ' : RState) (φ' : Nat) :
    (cuts W nd x t R ra).Region ((propPwC W nd).Outcome 0 x R ra t) (.out v σ' φ') := by
  intro s hpre m hm
  obtain ⟨ko, hko⟩ := infix_out hk
  obtain ⟨x', ⟨hrep', hacc', hgeo, hpk⟩, hmo⟩ := hm
  obtain ⟨hsp, hdf, hkept, hsaved, h14, h15, hal, hneed, harea, hlim, hφt, hrep, hext, hφ, hgoal, hrax, hkey⟩ :=
    hpre
  have e1 : t.regs.rsp.toBitVec = s.regs.rsp.toBitVec := by rw [hsp]
  have e2 : x.S = s.regs.r14.toBitVec := by rw [hsaved.2.2.2.2.1, h14]
  have e3 : x.B = s.regs.r15.toBitVec := by rw [hsaved.2.2.2.2.2, h15]
  obtain ⟨hsr, hsw⟩ := ret_cell (r' := s.regs.rsp.toBitVec) harea (by rw [hsp])
  have hok' : ConLecheX86.Hand.Kept.FrPwm.OK x.fe σ' (P.pwm x'.kept) := P.ok hrep'.2.2.2.2
  have hE' : EnvOKW x.fe σ'.store x'.img (envOf W x'.env) := hrep'.2.2.1
  have hslot : OutPut x'.img.us (envOf W x'.env).ews (ConLecheX86.F2.Prove.Kept.PwOut.key s) →
      ConLecheX86.F2.Prove.Kept.nres x'.img.us (ConLecheX86.F2.Prove.Kept.PwOut.key s) = false →
      ConLecheX86.Hand.Kept.PwRun.PwRun x.fe σ' (ConLecheX86.F2.Prove.Kept.PwOut.key s) (pwCode v) := by
    intro hput hn
    obtain ⟨⟨c, us', hv0⟩, hrk⟩ := hkey hput.1
    exact ConLecheX86.Hand.Kept.PwRun.pwRun_of_run hrep.1.wf (ovlFresh_of_rep hrep.2.2.1.rep)
      (P.res hrep.2.2.2.2) (hrk.trans hgoal)
      (ConLecheX86.F2.Prove.Kept.PwGuardImg.guard_of_put hrep'.1 hE' (hext.viewE? hv0) hput hn)
  have hOKA : ConLecheX86.Hand.Kept.FrPwm.OK x.fe σ'
      (outAfter (oargs W P σ' x' v) (ConLecheX86.F2.Prove.Kept.PwOut.key s)) :=
    ok_outAfter hok' hslot (Nat.mod_lt _ (by decide)) (by have := pwCode_le v; simp only [oargs]; omega)
  show Runs (Kraken.Labels.label! "prop_pw__out") _ _
  refine (ConLecheX86.F2.Prove.Kept.PwOut.out_meets hko hpp).use (x := oargs W P σ' x' v)
    (R := OutF W P x t x' φ' ∗ R) (ra := ra) ?_ ?_ ?_ ?_ (fun st hst => Eventually.done _ (Or.inl ?_))
  ·
    refine ConLecheX86.Prove.Kept.Tail.call_of_heap (by show s.regs.rsp.toBitVec.toNat % 16 = 8; rw [← e1]; exact hal)
      hdf (by decide) ?_
    simp only [ConLecheX86.F2.Prove.Kept.PwOut.outC_pre, BitVec.sub_zero, memRegion_zero, SepProp.emp_sepConj]
    show m ⊨ (s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗
      (OCells s.regs.r15.toBitVec s.regs.r14.toBitVec (oargs W P σ' x' v) (P.pwm x'.kept) ∗
        (OutF W P x t x' φ' ∗ R))
    rw [← e1, ← e2, ← e3, ← outMem_split W P x R ra t σ' x' v φ']
    exact hmo
  ·
    refine ⟨?_, ?_, hok'.1, outWF_of hrep'.1 hE', ?_, hE'.rep.eb_geom.2⟩
    · show x'.img.us.length ≤ 2 ^ 32
      rw [hrep'.1.arena.len]
      exact hrep'.1.wf.cap_le
    · show s.regs.rax.toBitVec.toNat % 2 ^ 32 = pwCode v
      rw [hrax]
      exact Nat.mod_eq_of_lt (by have := pwCode_le v; omega)
    · intro h0
      obtain ⟨⟨c, us', hv0⟩, -⟩ := hkey h0
      have hv' := hext.viewE? hv0
      refine ⟨ConLecheX86.Link.decodeE_isSome_of_view hrep'.1.wf hv', ?_⟩
      show tagAt x'.img.us (s.regs.r8.toBitVec.toNat % 2 ^ 32) = 4
      rw [tagAt_eq, (live_facts2 hrep'.1 hv').1]
      rfl
  ·
    refine ⟨?_, ?_, RdOK.of_wr (show ConLecheX86.Prove.Env.EnvAcc (envOf W x'.env) from hacc'.2.2.1).1,
      (P.acc hacc'.2.2.2.2).1⟩
    · show WrOK s.regs.r14.toBitVec 4096
      rw [← e2]
      exact hacc'.1.1
    · show RdOK s.regs.r15.toBitVec (4 * x'.img.us.length)
      rw [← e3]
      exact RdOK.of_wr hacc'.1.2.1
  · show X86WP.RdOK (s.regs.rsp.toBitVec - BitVec.ofNat 64 0) (0 + 8) ∧
      X86WP.WrOK (s.regs.rsp.toBitVec - BitVec.ofNat 64 0) (0 + 8)
    rw [BitVec.sub_zero]
    exact ⟨hsr, hsw⟩
  ·
    refine outcome_tail_res hst hsp hsaved Kept.intro (fun s' hr => ?_) (fun _ _ => trivial) (fun _ _ h => h.elim)
    have hQ : (KCells (KView.withEnv W) x.S x.B
          (keptAfter W P x' (outAfter (oargs W P σ' x' v) (ConLecheX86.F2.Prove.Kept.PwOut.key s))) ∗
        KnotWords x.S x.lim φ' x.e ∗ emp ∗ memRegion x.lo (t.regs.rsp.toBitVec.toNat - x.lo.toNat)) ⊢
        (propPwC W nd).post x t.noMem s' :=
      Entails.sepExists_right v (Entails.sepExists_right σ' (Entails.sepExists_right
        (keptAfter W P x' (outAfter (oargs W P σ' x' v) (ConLecheX86.F2.Prove.Kept.PwOut.key s)))
        (Entails.sepExists_right φ' (SepProp.pure_intro
          ⟨hgoal, by show s'.regs.rax.toBitVec.toNat = pwCode v; rw [hr]; exact hrax,
            ⟨hrep'.1, hrep'.2.1, hrep'.2.2.1, hrep'.2.2.2.1, P.ok_set hrep'.2.2.2.2 hOKA⟩,
            ⟨hgeo.1, hgeo.2.1, hgeo.2.2.1, hgeo.2.2.2.1,
              (KView.withEnv W).keptGeom_trans hgeo.2.2.2.2
                (P.geom_set (same_outAfter (oargs W P σ' x' v) (ConLecheX86.F2.Prove.Kept.PwOut.key s)))⟩,
            hext, hφ, hpk⟩))))
    refine Entails.trans ?_ hQ
    show OCells s.regs.r15.toBitVec s.regs.r14.toBitVec (oargs W P σ' x' v)
        (outAfter (oargs W P σ' x' v) (ConLecheX86.F2.Prove.Kept.PwOut.key s)) ∗ OutF W P x t x' φ' ⊢ _
    rw [← e2, ← e3, outPost_eq W P x t σ' x' v φ']
    exact SepProp.entails_refl _

end Out

end ConLecheX86.F2.Prove.F7.Pw164
