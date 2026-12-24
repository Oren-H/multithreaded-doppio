import ConLecheX86.F2.Prove.Walk.LrAsm
import ConLecheX86.F2.Prove.Walk.LrWasEnds
import ConLecheX86.F2.Prove.Walk.LrWasMiss
import ConLecheX86.F2.Prove.Walk.LrWasNotapp
import ConLecheX86.F2.Prove.Walk.LrWasProj
import ConLecheX86.F2.Prove.Walk.LrWasLet
import ConLecheX86.F2.Prove.Walk.LrWasKnA
import ConLecheX86.F2.Prove.Walk.LrWasKnB
import ConLecheX86.F2.Prove.Walk.LrWasJoinF
import ConLecheX86.F2.Prove.Walk.LrWasJoinT
import ConLecheX86.F2.Prove.Walk.LrWasJoinU
import ConLecheX86.F2.Prove.Walk.LrWasJoinV
import ConLecheX86.F2.Prove.Walk.LrWasApp
import ConLecheX86.F2.Prove.Walk.LrWasMkBin
import ConLecheX86.F2.Prove.Walk.LrWasMkLet
import ConLecheX86.F2.Prove.Walk.LrWasMkProj

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open ConLeche ConLecheX86.Model ConLecheX86.Model.Store ConLecheX86.Link ConLecheX86.Prove.Store
open_if_ns ConLecheX86.F2.Prove.Store

namespace ConLecheX86.F2.Prove.Walk.Lr.Was
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.Walk
open_if_ns ConLecheX86.F2.Prove.Walk

variable {V : Tables2} {Λ : LvSide} [XHost]

/-- The region of the table of applications, at every reservation. -/
def NtabR (V : Tables2) (Λ : LvSide) (dm : Nat) : Prop :=
  ∀ (dd : Nat) (x : LrArgs V Λ) (R : SepProp) (ra : Int64) (t : MachineData), Given V Λ dm dd x t →
    ∀ (c : LSt V Λ) (f' a' : Nat), (cuts V Λ dd x R ra t).Region (PostL V Λ dm dd x R ra t) (.ntab c f' a')

def MissB (V : Tables2) (Λ : LvSide) (dm : Nat) : Prop :=
  ∀ (dd : Nat) (x : LrArgs V Λ) (R : SepProp) (ra : Int64) (t : MachineData), Given V Λ dm dd x t →
    ∀ s, (cuts V Λ dd x R ra t).pre .miss s → (cuts V Λ dd x R ra t).mem .miss s s.dmem → cls x.img.us t.regs.rdi.toBitVec.toNat < 15 →
      Runs (Kraken.Labels.label! "inst_lr_was_b__miss") s (PostL V Λ dm dd x R ra t)

omit [XHost] in
theorem lpost_pl {x : LrArgs V Λ} {p : Wn.Place} {f : Store → Option (Handle × Store)} {t s : MachineData} : LPost { x with pl := p } f t s ⊢ LPost x f t s :=
  SepProp.sepExists_elim fun c => SepProp.pure_elim fun h =>
    Entails.sepExists_right c (SepProp.pure_intro ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.of_pl⟩)

theorem lrGo_regions {k : Nat} (hk : XInfixAt LrWasCode.code_inst_lr_was k) {dm dd : Nat} (cal : CalleesL V Λ dm) (hnt : NtabR V Λ dm) (hb : MissB V Λ dm)
    (ih : LrBelow V Λ dm dd) (x : LrArgs V Λ) (R : SepProp) (ra : Int64) (t : MachineData) (G : Given V Λ dm dd x t) (c : Cut V Λ) (hne : c ≠ .entry) :
    (cuts V Λ dd x R ra t).Region (PostL V Λ dm dd x R ra t) c := by
  cases c with
  | entry => exact absurd rfl hne
  | miss => exact r_miss hk ih x R ra t G (hb dd x R ra t G)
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

/-- The walk at one reservation, from the walk at every smaller one. -/
theorem lrGo_meets_at {k : Nat} (hk : XInfixAt LrWasCode.code_inst_lr_was k) {dm dd : Nat} (cal : CalleesL V Λ dm)
    (hsl : ConLecheX86.Prove.F7.cStackSlack ≤ 48 + dm) (hnt : NtabR V Λ dm) (hb : MissB V Λ dm) (ih : LrBelow V Λ dm dd) :
    (lrGoC V Λ dm dd).Meets dd (Kraken.Labels.label! "inst_lr_was") := by
  refine meets_at placeL (fun _ _ _ => rfl) (fun _ p _ h => ⟨h.1.at_pl p, h.2⟩) (fun _ _ _ h => h) (fun _ _ _ _ => lpost_pl) (fun _ _ _ _ h => h) (fun _ _ _ _ _ h => h) (fun _ _ _ => rfl) ?_
  rcases Nat.lt_or_ge dd (2 ^ 64) with hdd | hdd
  · intro x R ra t hcall hargs hacc hstk
    have hmem := sysv_call_heap (by lia) hcall
    obtain ⟨hal, hdf, _⟩ := hcall
    have G : Given V Λ dm dd x t := ⟨hargs.1, hacc, hstk, hdd, hal, hsl, hargs.2 ▸ Wn.slotW_lt _⟩
    refine (cuts V Λ dd x R ra t).runs_label (fun c => ?_) .entry rfl
      ⟨rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, hdf, rfl, hargs.2⟩ hmem
    by_cases hc : c = .entry
    · subst hc
      exact r_entry hk x R ra t G
    · exact lrGo_regions hk cal hnt hb ih x R ra t G c hc
  · exact Contract.Meets.of_large hdd _

theorem lrGo_meets {k : Nat} (hk : XInfixAt LrWasCode.code_inst_lr_was k) {dm : Nat} (cal : CalleesL V Λ dm)
    (hsl : ConLecheX86.Prove.F7.cStackSlack ≤ 48 + dm) (hnt : NtabR V Λ dm) (hb : MissB V Λ dm) (dd : Nat) :
    (lrGoC V Λ dm dd).Meets dd (Kraken.Labels.label! "inst_lr_was") := by
  induction dd using Nat.strongRecOn with
  | _ dd ih => exact lrGo_meets_at hk cal hsl hnt hb ih

theorem lrW_meets {dm dd : Nat} (h : (lrGoC V Λ dm dd).Meets dd (Kraken.Labels.label! "inst_lr_was")) : (Lr.lrWC V Λ dm dd).Meets dd (Kraken.Labels.label! "inst_lr_was") := by
  refine Contract.Meets.refine h fun x t m R ha hc _ => ?_
  refine ⟨x.marked x.ws.nst.wk.mark, SepProp.emp, ?_, ⟨ha.1.marked _, ha.2⟩, hc, fun s => ?_, fun _ h => h, fun _ _ he => he⟩
  · rw [sepConj_emp]; exact Entails.of_eq lrW_pre
  · rw [sepConj_emp]; exact lrW_post

end ConLecheX86.F2.Prove.Walk.Lr.Was
