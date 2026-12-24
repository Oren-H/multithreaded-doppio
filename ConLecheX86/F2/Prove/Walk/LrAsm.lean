import ConLecheX86.F2.Prove.Walk.LrEnds
import ConLecheX86.F2.Prove.Walk.LrOver
import ConLecheX86.F2.Prove.Walk.LrMiss
import ConLecheX86.F2.Prove.Walk.LrNotapp
import ConLecheX86.F2.Prove.Walk.LrProj
import ConLecheX86.F2.Prove.Walk.LrLet
import ConLecheX86.F2.Prove.Walk.LrKnA
import ConLecheX86.F2.Prove.Walk.LrKnB
import ConLecheX86.F2.Prove.Walk.LrJoinF
import ConLecheX86.F2.Prove.Walk.LrJoinT
import ConLecheX86.F2.Prove.Walk.LrJoinU
import ConLecheX86.F2.Prove.Walk.LrJoinV
import ConLecheX86.F2.Prove.Walk.LrApp
import ConLecheX86.F2.Prove.Walk.LrMkBin
import ConLecheX86.F2.Prove.Walk.LrMkLet
import ConLecheX86.F2.Prove.Walk.LrMkProj

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open ConLeche ConLecheX86.Model ConLecheX86.Model.Store ConLecheX86.Link ConLecheX86.Prove.Store
open_if_ns ConLecheX86.F2.Prove.Store

open ConLecheX86.F2.Prove.Walk.Whole (MeetsW)

namespace ConLecheX86.F2.Prove.Walk.Lr
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.Walk
open_if_ns ConLecheX86.F2.Prove.Walk

variable {V : Tables2} {Λ : LvSide} [XHost]

/-- The region of the table of applications, at every reservation. -/
def NtabR (V : Tables2) (Λ : LvSide) (dm : Nat) : Prop :=
  ∀ (dd : Nat) (x : LrArgs V Λ) (R : SepProp) (ra : Int64) (t : MachineData), Given V Λ dm dd x t →
    ∀ (c : LSt V Λ) (f' a' : Nat), (cuts V Λ dd x R ra t).Region (PostL V Λ dm dd x R ra t) (.ntab c f' a')

/-- **The walk without a guard takes over at the miss** of a node of height class below 15, at every reservation: what `inst_lr_go_b` gives (`B.lrGoB_from_miss`). -/
def MissB (V : Tables2) (Λ : LvSide) (dm : Nat) : Prop :=
  ∀ (dd : Nat) (x : LrArgs V Λ) (R : SepProp) (ra : Int64) (t : MachineData), Given V Λ dm dd x t →
    ∀ s, (cuts V Λ dd x R ra t).pre .miss s → (cuts V Λ dd x R ra t).mem .miss s s.dmem → cls x.img.us t.regs.rdi.toBitVec.toNat < 15 →
      Runs (Kraken.Labels.label! "inst_lr_go_b__miss") s (PostL V Λ dm dd x R ra t)

def MissD (V : Tables2) (Λ : LvSide) (dm : Nat) : Prop :=
  ∀ (dd : Nat), LrBelow V Λ dm dd → ∀ (x : LrArgs V Λ) (R : SepProp) (ra : Int64) (t : MachineData), Given V Λ dm dd x t →
    ∀ s, (cuts V Λ dd x R ra t).pre .miss s → (cuts V Λ dd x R ra t).mem .miss s s.dmem → Runs (Kraken.Labels.label! "inst_lr_go_d") s (PostL V Λ dm dd x R ra t)

omit [XHost] in
theorem LPre.at_pl {x : LrArgs V Λ} {t : MachineData} (h : LPre x t) (p : Wn.Place) : LPre { x with pl := p } t :=
  ⟨h.ok, h.vok, h.args, h.closed, h.kn, h.kok, h.top, h.wlen, h.wbase, h.memo, h.stamps, h.lok, h.r12, h.q, h.fits⟩

omit [XHost] in
theorem LOK.of_pl {x : LrArgs V Λ} {p : Wn.Place} {B S : BitVec 64} {c : LSt V Λ} (h : LOK { x with pl := p } B S c) : LOK x B S c :=
  ⟨h.ok, h.vok, h.vacc, h.grow, h.wlen, h.memo, h.stamps, h.ext, h.args, h.lok, h.lacc⟩

omit [XHost] in
theorem lpost_pl {x : LrArgs V Λ} {p : Wn.Place} {f : Store → Option (Handle × Store)} {t s : MachineData} : LPost { x with pl := p } f t s ⊢ LPost x f t s :=
  SepProp.sepExists_elim fun c => SepProp.pure_elim fun h =>
    Entails.sepExists_right c (SepProp.pure_intro ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.of_pl⟩)

theorem meets_ownW {dd : Nat} {C : Contract (LrArgs V Λ)} {e : Int64} (hpre : ∀ x p t, C.pre { x with pl := p } t = C.pre x t)
    (hargs : ∀ x p t, C.args x t → C.args { x with pl := p } t) (hacc : ∀ x p t, C.acc x t → C.acc { x with pl := p } t)
    (hpost : ∀ x p t s, C.post { x with pl := p } t s ⊢ C.post x t s) (hres : ∀ x p t s, C.res { x with pl := p } t s → C.res x t s)
    (hends : ∀ x p t a s, C.ends { x with pl := p } t a s → C.ends x t a s)
    (h : MeetsW { C with args := fun x t => C.args x t ∧ x.pl = Wn.Place.own (Wn.slotN (keyL x t)) } (lrX dd) dd e) : MeetsW C (lrX dd) dd e := by
  refine Whole.MeetsW.refine h fun x t m R ha hc _ => ?_
  obtain ⟨p, hp⟩ : ∃ p, p = Wn.Place.own (Wn.slotN (keyL x t)) := ⟨_, rfl⟩
  refine ⟨{ x with pl := p }, SepProp.emp, ?_, ⟨hargs _ _ _ ha, hp⟩, hacc _ _ _ hc, fun s => ?_, fun _ h => hres _ _ _ _ h, fun _ _ he => hends _ _ _ _ _ he, fun ra st hb => ?_⟩
  · rw [sepConj_emp]; exact Entails.of_eq (hpre _ _ _).symm
  · rw [sepConj_emp]; exact hpost _ _ _ _
  · obtain ⟨h1, h2, h3, h4, c, hc', hl, hm⟩ := hb
    rw [emp_sepConj] at hm
    exact ⟨h1, h2, h3, h4, c, hc'.of_pl, hl, hm⟩

theorem lrGo_regions {k : Nat} (hk : XInfixAt LrCode.code_inst_lr_go k) {dm dd : Nat} (cal : CalleesL V Λ dm) (hnt : NtabR V Λ dm) (hb : MissB V Λ dm) (hd : MissD V Λ dm)
    (ih : LrBelow V Λ dm dd) (iq : LrTBelow V Λ dm dd) (x : LrArgs V Λ) (R : SepProp) (ra : Int64) (t : MachineData) (G : Given V Λ dm dd x t) (c : Cut V Λ) (hne : c ≠ .entry) :
    (cuts V Λ dd x R ra t).Region (PostL V Λ dm dd x R ra t) c := by
  cases c with
  | entry => exact absurd rfl hne
  | miss => exact r_miss hk iq x R ra t G (hb dd x R ra t G) (hd dd ih x R ra t G)
  | notapp => exact r_notapp hk ih x R ra t G
  | proj sn i e w0 w1 => exact r_proj hk ih x R ra t G sn i e w0 w1
  | letE u v b w0 w1 => exact r_let hk ih x R ra t G u v b w0 w1
  | ntab c f' a' => exact hnt dd x R ra t G c f' a'
  | out c r => exact r_out hk x R ra t G c r
  | kl σ κ c => exact r_kl hk cal x R ra t G σ κ c
  | kn σ κ c =>
    cases σ with
    | f => exact r_kn_f hk cal x R ra t G κ c (done_depth G)
    | a => exact r_kn_a hk cal x R ra t G κ c (done_depth G)
    | t => exact r_kn_t hk cal x R ra t G κ c (done_depth G)
    | b => exact r_kn_b hk cal x R ra t G κ c (done_depth G)
    | u => exact r_kn_u hk cal x R ra t G κ c (done_depth G)
    | v => exact r_kn_v hk cal x R ra t G κ c (done_depth G)
    | w => exact r_kn_w hk cal x R ra t G κ c (done_depth G)
    | x => exact r_kn_x hk cal x R ra t G κ c (done_depth G)
  | kw σ κ st c r =>
    cases σ with
    | f => exact r_kwf hk ih x R ra t G κ st c r
    | a => exact r_kwa hk cal x R ra t G κ st c r
    | t => exact r_kwt hk ih x R ra t G κ st c r
    | b => exact r_kwb hk cal x R ra t G κ st c r
    | u => exact r_kwu hk ih x R ra t G κ st c r
    | v => exact r_kwv hk ih x R ra t G κ st c r
    | w => exact r_kww hk cal x R ra t G κ st c r
    | x => exact r_kwx hk cal x R ra t G κ st c r

theorem lrGo_miss_at {k : Nat} (hk : XInfixAt LrCode.code_inst_lr_go k) {dm dd : Nat} (cal : CalleesL V Λ dm) (hnt : NtabR V Λ dm) (hb : MissB V Λ dm) (hd : MissD V Λ dm)
    (ih : LrBelow V Λ dm dd) (iq : LrTBelow V Λ dm dd) {x : LrArgs V Λ} {R : SepProp} {ra : Int64} {t s : MachineData} (G : Given V Λ dm dd x t) (hpre : (cuts V Λ dd x R ra t).pre .miss s)
    (hm : (cuts V Λ dd x R ra t).mem .miss s s.dmem) : Runs (Kraken.Labels.label! "inst_lr_go__miss") s (PostL V Λ dm dd x R ra t) :=
  GoN.runs_below (cuts V Λ dd x R ra t) (N := 60)
    (fun j s hp hlt m hm => lrGo_regions hk cal hnt hb hd ih iq x R ra t G j (by rintro rfl; exact Nat.lt_irrefl _ hlt) s hp m hm) (i := .miss) rfl hpre (by show 59 < 60; decide) hm

/-- The walk at one reservation, from the walk at every smaller one. -/
theorem lrGo_meets_at (look : Wn.Look.LookRuns) {ko : Nat} (hko : XInfixAt WkCode.code_wk_over_l ko) {k : Nat} (hk : XInfixAt LrCode.code_inst_lr_go k) {dm dd : Nat} (cal : CalleesL V Λ dm)
    (hsl : ConLecheX86.Prove.F7.cStackSlack ≤ 48 + dm) (hnt : NtabR V Λ dm) (hb : MissB V Λ dm) (hd : MissD V Λ dm) (ih : LrBelow V Λ dm dd) (iq : LrTBelow V Λ dm dd) :
    MeetsW (lrGoC V Λ dm dd) (lrX dd) dd (Kraken.Labels.label! "inst_lr_go") := by
  refine meets_ownW (fun _ _ _ => rfl) (fun _ p _ h => ⟨h.1.at_pl p, h.2⟩) (fun _ _ _ h => h) (fun _ _ _ _ => lpost_pl) (fun _ _ _ _ h => h) (fun _ _ _ _ _ h => h) ?_
  rcases Nat.lt_or_ge dd (2 ^ 64) with hdd | hdd
  · intro x R ra t hcall hargs hacc hstk
    have hmem := sysv_call_heap (by lia) hcall
    obtain ⟨hal, hdf, _⟩ := hcall
    have G : Given V Λ dm dd x t := ⟨hargs.1, hacc, hstk, hdd, hal, hsl, hargs.2 ▸ Wn.isPlace_slot _⟩
    have h24 : 24 ≤ dd := by have h1 := G.args.2.2.2.2.2.2.2.2; unfold ConLecheX86.Prove.F7.cStackSlack at hsl; lia
    refine (cuts V Λ dd x R ra t).runs_label (fun c => ?_) .entry rfl
      ⟨rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, hdf, rfl, hargs.2⟩ hmem
    by_cases hc : c = .entry
    · subst hc
      exact r_entry hk x R ra t G (over_l look hko G h24 fun w i G' s' hp hm => lrGo_miss_at hk cal hnt hb hd ih iq G' hp hm)
    · exact lrGo_regions hk cal hnt hb hd ih iq x R ra t G c hc
  · exact Whole.MeetsW.of_large hdd _

/-- **`inst_lr_go` meets its contract at every reservation.** -/
theorem lrGo_meets (look : Wn.Look.LookRuns) {ko : Nat} (hko : XInfixAt WkCode.code_wk_over_l ko) {k : Nat} (hk : XInfixAt LrCode.code_inst_lr_go k) {dm : Nat} (cal : CalleesL V Λ dm)
    (hsl : ConLecheX86.Prove.F7.cStackSlack ≤ 48 + dm) (hnt : NtabR V Λ dm) (hb : MissB V Λ dm) (hd : MissD V Λ dm) (st : SilentT V Λ dm) (dd : Nat) :
    MeetsW (lrGoC V Λ dm dd) (lrX dd) dd (Kraken.Labels.label! "inst_lr_go") := by
  induction dd using Nat.strongRecOn with
  | _ dd ih => exact lrGo_meets_at look hko hk cal hsl hnt hb hd ih (st.below ih)

end ConLecheX86.F2.Prove.Walk.Lr
