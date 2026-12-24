import ConLecheX86.F2.Prove.UwL.Given
import ConLecheX86.F2.Prove.F5.HasLooseBVarLemmas2
import ConLecheX86.F2.Models.Head.Safe
import ConLecheX86.Prove.F7.WcR4Aux
import ConLecheX86.Prove.F7.UnfoldDefBase

open Kraken.X64

open ConLeche
open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Model.M3c ConLecheX86.Link ConLecheX86.Prove.Store ConLecheX86.Link.Head
open ConLecheX86.F2.Prove.F7
open ConLecheX86.F2.Prove.F7.Loop (HDL limW uwlC resUW costUW)
open ConLecheX86.Prove.F7 (LiveE KnotWords fuelTop cStackSlack)

namespace ConLecheX86.F2.Prove.UwL

noncomputable section

/-! ## The limit's word -/

theorem limW_toNat (lim : Option Nat) : (limW lim).toNat = limWord lim := by
  cases lim with
  | none => rfl
  | some r =>
    show (if r < 2 ^ 64 then BitVec.ofNat 64 r else BitVec.allOnes 64).toNat = min r (2 ^ 64 - 1)
    by_cases h : r < 2 ^ 64
    · rw [ite_eq_left h, BitVec.toNat_ofNat, Nat.mod_eq_of_lt h, Nat.min_eq_left (by omega)]
    · rw [ite_eq_right h, Nat.min_eq_right (by omega)]; rfl

theorem rank_lt (hint : ReducibilityHint) : rankOf hint < 2 ^ 64 := by
  cases hint <;> simp only [rankOf] <;> omega

theorem rank_nat {w : BitVec 64} {hint : ReducibilityHint} (h : w = BitVec.ofNat 64 (rankOf hint)) : w.toNat = rankOf hint := by
  rw [h, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (rank_lt hint)]

/-! ## The model of the question -/

section Look

variable {fe : EnvV} {lim : Option Nat} {σ : RState} {b h : Handle}

/-- The body is no application. -/
theorem look_other {v : NodeE} (hv : σ.store.viewE? b = some v) (hn : ∀ f a, v ≠ .app f a) : coreLook fe lim b σ = .ok (false, σ) := by
  unfold coreLook
  rw [runB (ConLecheX86.Link.viewE_ok.mpr ⟨hv, rfl⟩)]
  cases v <;> first | rfl | exact absurd rfl (hn _ _)

/-- The head is no constant and no lambda. -/
theorem look_nohead {v : NodeE} (hb : ∃ f a, σ.store.viewE? b = some (.app f a)) (hf : Red.appFnS σ.store b = some h) (hv : σ.store.viewE? h = some v)
    (hn : ∀ n us, v ≠ .const n us) (hl : ∀ ty bb, v ≠ .lam ty bb) : coreLook fe lim b σ = .ok (false, σ) := by
  obtain ⟨f, a, hb⟩ := hb
  unfold coreLook
  rw [runB (ConLecheX86.Link.viewE_ok.mpr ⟨hb, rfl⟩)]
  dsimp only
  rw [runB (ConLecheX86.Link.Red.appFn_ok.mpr ⟨hf, rfl⟩), runB (ConLecheX86.Link.viewE_ok.mpr ⟨hv, rfl⟩)]
  cases v <;> first | rfl | exact absurd rfl (hn _ _) | exact absurd rfl (hl _ _)

/-- The head is a lambda. -/
theorem look_lam {ty bb : Handle} (hb : ∃ f a, σ.store.viewE? b = some (.app f a)) (hf : Red.appFnS σ.store b = some h)
    (hv : σ.store.viewE? h = some (.lam ty bb)) : coreLook fe lim b σ = .ok (true, σ) := by
  obtain ⟨f, a, hb⟩ := hb
  unfold coreLook
  rw [runB (ConLecheX86.Link.viewE_ok.mpr ⟨hb, rfl⟩)]
  dsimp only
  rw [runB (ConLecheX86.Link.Red.appFn_ok.mpr ⟨hf, rfl⟩), runB (ConLecheX86.Link.viewE_ok.mpr ⟨hv, rfl⟩)]
  rfl

/-- What a record at the head says. -/
def lookAns (fe : EnvV) (lim : Option Nat) (n : Handle) : Option CInfoH → Bool
  | some (.recInfo ..) => true
  | some (.defnInfo _ _ hint) => !codedH fe n && decide (limWord lim < rankOf hint)
  | _ => false

/-- A record that is no recursor and no definition. -/
theorem lookAns_other {n : Handle} {c : CInfoH} (h6 : ConLecheX86.Prove.Env.ckOf c ≠ 6) (h2 : ConLecheX86.Prove.Env.ckOf c ≠ 2) :
    lookAns fe lim n (some c) = false := by
  cases c <;> simp [ConLecheX86.Prove.Env.ckOf] at h2 h6 <;> rfl

/-- The head is a constant: what its record says. -/
theorem look_const {n us : Handle} (hb : ∃ f a, σ.store.viewE? b = some (.app f a)) (hf : Red.appFnS σ.store b = some h)
    (hv : σ.store.viewE? h = some (.const n us)) {o : Option CInfoH} (ho : fe.base.findH σ.store n = o) :
    coreLook fe lim b σ = .ok (lookAns fe lim n o, σ) := by
  obtain ⟨f, a, hb⟩ := hb
  unfold coreLook
  rw [runB (ConLecheX86.Link.viewE_ok.mpr ⟨hb, rfl⟩)]
  dsimp only
  rw [runB (ConLecheX86.Link.Red.appFn_ok.mpr ⟨hf, rfl⟩), runB (ConLecheX86.Link.viewE_ok.mpr ⟨hv, rfl⟩)]
  dsimp only
  rw [runB (show linkC fe n σ = .ok (fe.base.findH σ.store n, σ) from rfl), ho]
  cases o with
  | none => rfl
  | some c => cases c <;> rfl

end Look

/-! ## A name's link and its number -/

theorem link_found {st : Store} {V : EnvV} {img : StoreImg2} {e : ConLecheX86.Prove.Env.EnvImg} {n : Handle} {v : NodeN}
    (hr : ConLecheX86.F2.Prove.Env.EnvRep st V img e) (hn : st.node? n = some (.n v)) :
    ((img.us.getD (n + 4) 0#32).toNat = 0 → V.base.findH st n = none) ∧
    ((img.us.getD (n + 4) 0#32).toNat ≠ 0 → ∃ c, V.base.findH st n = some c ∧ V.findV st n = some c ∧
      ConLecheX86.Prove.Env.CRecOK e.ews e.et (img.us.getD (n + 4) 0#32).toNat c) := by
  rw [← ConLecheX86.F2.Prove.Env.nw_toNat]
  refine ⟨fun h => ConLecheX86.F2.Prove.Env.findH_none hr hn h, fun hw => ?_⟩
  obtain ⟨hiff, hk⟩ := hr.word n v hn
  have hd : st.declOf n ≠ 0 := fun h => hw (hiff.mp h)
  obtain ⟨k, hk1⟩ : ∃ k, st.declOf n = k + 1 := ⟨st.declOf n - 1, by omega⟩
  have hoff := hk k hk1
  have hklt : k < V.base.consts.size := by
    have := (List.getElem?_eq_some_iff.mp hoff).1
    rw [hr.off_len] at this; exact this
  obtain ⟨c, hc⟩ : ∃ c, V.base.consts[k]? = some c := ⟨_, Array.getElem?_eq_getElem hklt⟩
  have hf : V.base.findH st n = some c := by
    unfold EnvT.findH
    rw [hk1]
    exact hc
  refine ⟨c, hf, ?_, hr.crec k c _ hc hoff⟩
  have hovl : V.ovl.find? (fun c => c.cv.name == n) = none := by
    apply ConLecheX86.Prove.Env.find?_none_of_rev
    intro j c' hc'
    have hname := ConLecheX86.F2.Prove.Env.ovl_name hr hc'
    have hfr := (hr.fresh j (ConLecheX86.F2.Prove.Env.ovl_idx_lt hr hc')).2.1
    simp only [beq_eq_false_iff_ne]
    intro he
    rw [hname] at he
    rw [he] at hfr
    exact hw hfr
  unfold EnvV.findV
  rw [hovl]
  exact hf

/-- A constant node's name, its unit 2. -/
theorem name_unit {us : List (BitVec 32)} {c nm l : Nat} (hpk : u64At us (c + 2) = pack nm l) (hn : nm < 2 ^ 32) :
    (BitVec.setWidth 64 (us.getD (c + 2) 0#32)).toNat = nm := by
  have h1 := ConLecheX86.Prove.Store.u64At_low us (c + 2)
  rw [hpk] at h1
  rw [BitVec.toNat_setWidth, show (0#32 : BitVec 32) = 0 from rfl, ← h1]
  simp only [pack, BitVec.toNat_ofNat]
  omega

theorem byte24 : ∀ v : BitVec 8, (v &&& 24#8 = 0#8) ↔ v.toNat % 32 < 8 := by decide

/-- The flag byte's bits 3 and 4 are 0: the name has no number. -/
theorem num_byte (u : BitVec 32) : (BitVec.setWidth 8 u &&& 24#8 = 0#8) ↔ ¬ 8 ≤ u.toNat % 32 := by
  rw [byte24, BitVec.toNat_setWidth]
  constructor <;> intro h <;> omega

/-- The words of a record that the text reads lie in the table. -/
theorem rec_idx {ob : BitVec 64} {o lim len : Nat} (hob : ob.toNat = o) (h6 : o + 6 ≤ lim) (hl : lim ≤ len) (hcap : len < 2 ^ 32) :
    (ob * 8#64).toNat / 8 < len ∧ (ob * 8#64 + 1#64).toNat / 8 < len ∧ (ob * 8#64 + 24#64).toNat / 8 < len ∧ (ob * 8#64 + 24#64).toNat / 8 = o + 3 ∧
      (ob * 8#64 + 20#64).toNat / 8 < len ∧ 8 * o < 2 ^ 64 ∧ o + 6 ≤ len := by
  refine ⟨?_, ?_, ?_, ?_, ?_, by omega, by omega⟩
  · rw [BitVec.toNat_mul, hob, BitVec.toNat_ofNat]; omega
  · rw [BitVec.toNat_add, BitVec.toNat_mul, hob, BitVec.toNat_ofNat, BitVec.toNat_ofNat]; omega
  · rw [BitVec.toNat_add, BitVec.toNat_mul, hob, BitVec.toNat_ofNat, BitVec.toNat_ofNat]; omega
  · rw [BitVec.toNat_add, BitVec.toNat_mul, hob, BitVec.toNat_ofNat, BitVec.toNat_ofNat]; omega
  · rw [BitVec.toNat_add, BitVec.toNat_mul, hob, BitVec.toNat_ofNat, BitVec.toNat_ofNat]; omega

theorem byte8 (w : BitVec 64) : (BitVec.setWidth 32 (BitVec.setWidth 8 (w >>> 8))).toNat = fld w 8 8 := by
  have hlt : fld w 8 8 < 2 ^ 32 := Nat.lt_of_lt_of_le (Nat.mod_lt _ (Nat.two_pow_pos 8)) (by decide)
  rw [BitVec.toNat_setWidth, BitVec.toNat_setWidth, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
  exact Nat.mod_eq_of_lt hlt

theorem rank_word (w : BitVec 64) : w + 4294967296#64 = BitVec.ofNat 64 (rankOf (.regular w.toNat)) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
  show (w.toNat + 4294967296 % 18446744073709551616) % 18446744073709551616 = (4294967296 + w.toNat) % 18446744073709551616 % 18446744073709551616
  omega

theorem hint_rank {w0 w3 : BitVec 64} {hint : ReducibilityHint} (h : ConLecheX86.Prove.Env.HintAt w0 w3 hint) :
    (BitVec.setWidth 32 (BitVec.setWidth 8 (w0 >>> 8)) = 1#32 → 8589934592#64 = BitVec.ofNat 64 (rankOf hint)) ∧
    (BitVec.setWidth 32 (BitVec.setWidth 8 (w0 >>> 8)) = 2#32 → w3 + 4294967296#64 = BitVec.ofNat 64 (rankOf hint)) ∧
    ((BitVec.setWidth 32 (BitVec.setWidth 8 (w0 >>> 8)) == 1#32) = false → (BitVec.setWidth 32 (BitVec.setWidth 8 (w0 >>> 8)) == 2#32) = false →
      1#64 = BitVec.ofNat 64 (rankOf hint)) := by
  have hb := byte8 w0
  generalize BitVec.setWidth 32 (BitVec.setWidth 8 (w0 >>> 8)) = B at hb ⊢
  cases hint with
  | «abbrev» =>
    have h0 : fld w0 8 8 = 1 := h
    rw [h0] at hb
    have e1 : B = 1#32 := BitVec.eq_of_toNat_eq hb
    subst e1
    exact ⟨fun _ => by decide, fun e => absurd e (by decide), fun e => absurd e (by decide)⟩
  | regular m =>
    have h0 : fld w0 8 8 = 2 := h.1
    rw [h0] at hb
    have e1 : B = 2#32 := BitVec.eq_of_toNat_eq hb
    subst e1
    exact ⟨fun e => absurd e (by decide), fun _ => by rw [← h.2]; exact rank_word w3, fun _ e => absurd e (by decide)⟩
  | _ =>
    have h0 : fld w0 8 8 = 0 := h
    rw [h0] at hb
    exact ⟨fun e => by rw [e] at hb; exact absurd hb (by decide), fun e => by rw [e] at hb; exact absurd hb (by decide), fun _ _ => rfl⟩

/-! ## A node's header -/

/-- The tag byte tested. -/
theorem tag8_iff {us : List (BitVec 32)} {j c : Nat} {v : NodeE} (htag : fld (hdrAt us j) 0 8 = tagOf (Node.e v)) (hc : c < 256) :
    BitVec.setWidth 8 (us.getD j 0#32) = BitVec.ofNat 8 c ↔ tagOf (Node.e v) = c := by
  have h := tag32u us j
  rw [htag, BitVec.toNat_setWidth] at h
  have hlt := (BitVec.setWidth 8 (us.getD j 0#32)).isLt
  constructor
  · intro h6
    rw [h6, BitVec.toNat_ofNat] at h
    omega
  · intro h6
    apply BitVec.eq_of_toNat_eq
    rw [h6] at h
    rw [BitVec.toNat_ofNat]
    omega

theorem const_of_tag {v : NodeE} (h : tagOf (.e v) = 4) : ∃ n us, v = .const n us := by
  cases v <;> simp [tagOf] at h ⊢

theorem notconst_of_tag {v : NodeE} (h : tagOf (.e v) ≠ 4) : ∀ n us, v ≠ .const n us := by
  intro n us e; subst e; simp [tagOf] at h

theorem headLam_of_tag {v : NodeE} (h : tagOf (.e v) = 6) : ∃ ty b, v = .lam ty b := by
  cases v <;> simp [tagOf] at h ⊢

theorem headNotlam_of_tag {v : NodeE} (h : tagOf (.e v) ≠ 6) : ∀ ty b, v ≠ .lam ty b := by
  intro ty b e; subst e; simp [tagOf] at h

theorem app_of_tag {v : NodeE} (h : tagOf (.e v) = 5) : ∃ f a, v = .app f a := (ConLecheX86.F2.Prove.F5.Spine.tag_app_iff v).mp h

theorem notapp_of_tag {v : NodeE} (h : tagOf (.e v) ≠ 5) : ∀ f a, v ≠ .app f a :=
  fun f a e => h ((ConLecheX86.F2.Prove.F5.Spine.tag_app_iff v).mpr ⟨f, a, e⟩)

/-! ## The way, one step on -/

section Steps

variable [XHost] {W : KView} {E : Env} {x : KArgs (KView.withEnv W) HDL} {R : SepProp} {ra : Int64} {t : MachineData}

/-- Two states with the registers that the body's cuts name. -/
structure Same (s s' : MachineData) : Prop where
  rsp : s'.regs.rsp = s.regs.rsp
  rbx : s'.regs.rbx = s.regs.rbx
  rbp : s'.regs.rbp = s.regs.rbp
  r9 : s'.regs.r9 = s.regs.r9
  r12 : s'.regs.r12 = s.regs.r12
  r13 : s'.regs.r13 = s.regs.r13
  r14 : s'.regs.r14 = s.regs.r14
  r15 : s'.regs.r15 = s.regs.r15
  df : s'.df = s.df

theorem Way.nextC {g : St (KView.withEnv W)} {run run' : RM (Option (Handle × Nat))} {s s' : MachineData} (h : Way E x t g run s) (he : run g.σ = run' g.σ)
    (h14 : s'.regs.r14 = s.regs.r14) (h15 : s'.regs.r15 = s.regs.r15) (hdf : s'.df = s.df) : Way E x t g run' s' :=
  { step := h.step.trans he, rep := h.rep, geo := h.geo, ext := h.ext, fuel := h.fuel, pads := h.pads
    r14 := h14.trans h.r14, r15 := h15.trans h.r15, df := hdf.trans h.df }

/-- **The body's facts at the next cut**: another form of what is left of the model, the registers kept. -/
theorem Body.nextC {g : St (KView.withEnv W)} {run run' : RM (Option (Handle × Nat))} {v : Handle} {args : List Handle} {raw : Option Handle}
    {s s' : MachineData} (h : Body E x t g run v args raw s) (he : run g.σ = run' g.σ) (hs : Same s s') : Body E x t g run' v args raw s' := by
  obtain ⟨hw, ⟨⟨h1, h2, h3, h4, h5, h6, h7⟩, hb1, hb2, hb3⟩, hl, ha, hr⟩ := h
  obtain ⟨e1, e2, e3, e4, e5, e6, e7, e8, e9⟩ := hs
  refine ⟨hw.nextC he e7 e8 e9, ⟨⟨?_, ?_, ?_, h4, h5, ?_, ?_⟩, ?_, ?_, ?_⟩, hl, ha, hr⟩
  · rw [e1, e6]; exact h1
  · rw [e6]; exact h2
  · rw [e5]; exact h3
  · rw [e1]; exact h6
  · rw [e1]; exact h7
  · rw [e2]; exact hb1
  · rw [e3]; exact hb2
  · rw [e4, e1, e6]; exact hb3

theorem Ent.rep (h : Ent E x t) : KRep (KView.withEnv W) x.fe x.x x.σ := h.args.1.2.2.2.1

theorem Ent.kacc (h : Ent E x t) : KAcc (KView.withEnv W) x.S x.B x.x := h.acc.1

theorem Way.rB {g : St (KView.withEnv W)} {run : RM (Option (Handle × Nat))} {s : MachineData} (h : Way E x t g run s) (hE : Ent E x t) :
    s.regs.r15.toBitVec = x.B := by rw [h.r15]; exact hE.args.1.2.1

theorem Way.rS {g : St (KView.withEnv W)} {run : RM (Option (Handle × Nat))} {s : MachineData} (h : Way E x t g run s) (hE : Ent E x t) :
    s.regs.r14.toBitVec = x.S := by rw [h.r14]; exact hE.args.1.1

theorem Way.kacc {g : St (KView.withEnv W)} {run : RM (Option (Handle × Nat))} {s : MachineData} (h : Way E x t g run s) (hE : Ent E x t) :
    KAcc (KView.withEnv W) x.S x.B g.x := KAcc.of_geom hE.kacc h.geo

/-- The arena may be read at `r15`. -/
theorem Way.rdB {g : St (KView.withEnv W)} {run : RM (Option (Handle × Nat))} {s : MachineData} (h : Way E x t g run s) (hE : Ent E x t) :
    RdOK s.regs.r15.toBitVec (4 * g.x.img.us.length) := by
  rw [h.rB hE]; exact (h.kacc hE).1.2.1

/-- **The body of a lambda whose variables lie below `i` has them below `i + 1`.** -/
theorem At.lam {g : St (KView.withEnv W)} {v b ty bb : Handle} {i k : Nat} (h : At g v b i k) (hok : StoreImgOK2 g.σ.store g.x.img)
    (hv : g.σ.store.viewE? b = some (.lam ty bb)) (hi : i < k) : At g v bb (i + 1) k := by
  refine ⟨by omega, by omega, (ConLecheX86.Prove.F7.WhnfCore.lam_kids_live hok.wf hv).2, fun h0 => ?_⟩
  obtain ⟨T, hT, hG⟩ := h.bnd h0
  rw [ConLecheX86.Link.decodeE_of_view hok.wf hv] at hT
  obtain ⟨et, eb, -, hb, rfl⟩ := ConLecheX86.Link.opt2_eq_some.1 hT
  obtain ⟨h1, h2⟩ := hG
  simp only [Expr.looseBVarsBounded, Bool.and_eq_true] at h1
  exact ⟨eb, hb, h1.2, h2.2⟩

end Steps

/-! ## The memory of the modes with the arena and the environment's table apart -/

section Memory

variable [XHost] {W : KView}

/-- The knot's cells without the arena, the table's place and the table's words. -/
def KRestE (S : BitVec 64) (B : BitVec 64) (y : KImg (KView.withEnv W)) : SepProp :=
  ((S + 72#64) ↦₆₄ BitVec.ofNat 64 y.img.top) ∗ ((S + 80#64) ↦₆₄ BitVec.ofNat 64 y.img.limit) ∗ ((S + 88#64) ↦₆₄ BitVec.ofNat 64 (y.img.limit - 3)) ∗
    HotCellsApp2 S y.img.tapp ∗ ConLecheX86.Prove.Store.HotCellsLam2 S y.img.tlam ∗ ConLecheX86.Prove.Store.HotCellsPi2 S y.img.tpi ∗
    (KView.withEnv W).T.cells S y.tv ∗
    (((S + 1256#64) ↦₆₄ (y.env.eb + BitVec.ofNat 64 (8 * y.env.et))) ∗
      ((S + 1264#64) ↦₆₄ (y.env.eb + BitVec.ofNat 64 (8 * y.env.ews.length))) ∗
      ((S + 536#64) ↦₆₄ BitVec.ofNat 64 y.env.n) ∗ ((S + 544#64) ↦₆₄ (y.env.rb + BitVec.ofNat 64 (8 * y.env.rt))) ∗
      ((S + 1392#64) ↦₆₄ y.env.rb) ∗ ((S + 1400#64) ↦₆₄ y.env.ob) ∗ ((S + 1448#64) ↦₆₄ y.env.mb) ∗
      (y.env.ob ↦₆₄* y.env.ows) ∗ (y.env.mb ↦₆₄* y.env.mws) ∗ (y.env.rb ↦₆₄* y.env.rws)) ∗
    ConLecheX86.Prove.Store.pointsToWords32 (S + 8192#64) y.hs ∗ (KView.withEnv W).keptCells S B y.kept

theorem kcells_env (S B : BitVec 64) (y : KImg (KView.withEnv W)) :
    KCells (KView.withEnv W) S B y =
      X86WP.Heap.pointsToWords32 B y.img.us ∗ (((S + 1248#64) ↦₆₄ y.env.eb) ∗ ((y.env.eb ↦₆₄* y.env.ews) ∗ KRestE S B y)) := by
  rw [kcells_split]
  simp only [KRest, KRestE, sepConj_assoc]
  rw [show (KView.withEnv W).envCells S B y.env = ConLecheX86.Prove.Env.EnvCells S y.env from rfl]
  simp only [ConLecheX86.Prove.Env.EnvCells, sepConj_assoc]
  ac_rfl

variable (x : KArgs (KView.withEnv W) HDL) (R : SepProp) (ra : Int64) (t : MachineData)

/-- Mode L without the arena, the table's place and the table's words. -/
def MemLe (g : St (KView.withEnv W)) (k : Nat) (Bf : SepProp) (raw : Option Handle) (r0 b : BitVec 64) : SepProp :=
  TailFr ra t r0 ∗ (KRestE x.S x.B g.x ∗ (KnotWords x.S x.lim g.φ x.e ∗ (memRegion x.lo (b.toNat - x.lo.toNat) ∗ (memRegion b (bufSz k - 4 * k) ∗ (Bf ∗
    ((memRegion (r0 - 80#64) 24 ∗ (LCell raw (r0 - 56#64) ∗ memRegion (r0 - 48#64) 48)) ∗ R))))))

theorem memL_eq (g : St (KView.withEnv W)) (k : Nat) (Bf : SepProp) (raw : Option Handle) (r0 b : BitVec 64) :
    MemL x R ra t g k Bf raw r0 b = X86WP.Heap.pointsToWords32 x.B g.x.img.us ∗
      (((x.S + 1248#64) ↦₆₄ g.x.env.eb) ∗ ((g.x.env.eb ↦₆₄* g.x.env.ews) ∗ MemLe x R ra t g k Bf raw r0 b)) := by
  simp only [MemL, MemLe, Knot, kcells_env, sepConj_assoc]
  ac_rfl

end Memory

end

end ConLecheX86.F2.Prove.UwL
