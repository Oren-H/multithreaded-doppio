import ConLecheX86.F2.Prove.Walk.GoPEntry
import ConLecheX86.F2.Prove.Walk.GoPApp
import ConLecheX86.F2.Prove.Walk.GoPAppA
import ConLecheX86.F2.Prove.Walk.GoPAppE
import ConLecheX86.F2.Prove.Walk.GoPAppEn
import ConLecheX86.F2.Prove.Walk.GoPAppT
import ConLecheX86.F2.Prove.Walk.GoPBin
import ConLecheX86.F2.Prove.Walk.GoPLet
import ConLecheX86.F2.Prove.Walk.GoPProj
import ConLecheX86.F2.Prove.Walk.GoPBvar

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open ConLeche ConLecheX86.Model ConLecheX86.Model.Store ConLecheX86.Link ConLecheX86.Prove.Store
open ConLecheX86.F2.Prove.Walk

namespace ConLecheX86.F2.Prove.Walk.GoP

variable [XHost]

/-- The walk at the reservation `dd`, given the walk at every smaller one. -/
theorem goP_meets_below {V : Tables2} {dm dd : Nat} (cal : CalleesM V dm) (ih : GoBelowP V dm dd)
    {k : Nat} (hk : XInfixAt GoCode.code_inst_rev_go_p k) :
    (goPC V dm dd).Meets dd (Kraken.Labels.label! "inst_rev_go_p") := by
  rcases Nat.lt_or_ge dd (2 ^ 64) with hdd | hdd
  · intro x R ra t hcall hargs hacc hstk
    have hmem := sysv_call_heap (by lia) hcall
    obtain ⟨hal, hdf, _⟩ := hcall
    refine (cuts V dm dd x R ra t).runs_label (fun c => ?_) .entry rfl rfl hmem
    cases c with
    | entry => exact r_entry hk x R ra t hargs hacc hstk hal hdf hdd
    | app_g f a => exact r_app_g hk ih x R ra t hargs hacc hstk hal hdd f a
    | app_gc f a => exact r_app_gc hk ih x R ra t hargs hacc hstk hal hdd f a
    | app_e f a w => exact r_app_e hk x R ra t hargs hacc hstk hal hdd f a w
    | app_en f a w => exact r_app_en hk cal x R ra t hargs hacc hstk hal hdd f a w
    | app_et f a w => exact r_app_et hk cal x R ra t hargs hacc hstk hal hdd f a w
    | app_fw f a y => exact r_app_f hk ih x R ra t hargs hacc hstk hal hdd f a y
    | app_av f a f' y => exact r_app_av hk x R ra t hargs hacc f a f' y
    | app_a f a f' y => exact r_app_a hk cal x R ra t hargs hacc hstk hal hdd f a f' y
    | app_t f a f' w y => exact r_app_t hk cal x R ra t hargs hacc hstk hal hdd f a f' w y
    | bvar => exact r_bvar hk x R ra t hargs hacc hstk hal hdd
    | bin lam => exact r_bin hk ih x R ra t hargs hacc hstk hal hdd lam
    | bin_tv lam ty b => exact r_bin_tv hk x R ra t hargs hacc lam ty b
    | bin_t lam ty b y => exact r_bin_t hk ih x R ra t hargs hacc hstk hal hdd lam ty b y
    | bin_bv lam ty b ty' y => exact r_bin_bv hk x R ra t hargs hacc lam ty b ty' y
    | bin_b lam ty b ty' y => exact r_bin_b hk cal x R ra t hargs hacc hstk hal hdd lam ty b ty' y
    | lett => exact r_lett hk ih x R ra t hargs hacc hstk hal hdd
    | let_t ty v b y => exact r_let_t hk ih x R ra t hargs hacc hstk hal hdd ty v b y
    | let_v ty v b ty' y => exact r_let_v hk ih x R ra t hargs hacc hstk hal hdd ty v b ty' y
    | let_b ty v b ty' v' y => exact r_let_b hk cal x R ra t hargs hacc hstk hal hdd ty v b ty' v' y
    | proj => exact r_proj hk ih x R ra t hargs hacc hstk hal hdd
    | proj_xv sn i e => exact r_proj_xv hk x R ra t hargs hacc sn i e
    | proj_x sn i e y => exact r_proj_x hk cal x R ra t hargs hacc hstk hal hdd sn i e y
  · exact Contract.Meets.of_large hdd _

/-- **`inst_rev_go_p` meets its contract at every reservation**, given the makers. -/
theorem goP_meets_at {V : Tables2} {dm : Nat} (cal : CalleesM V dm) {k : Nat} (hk : XInfixAt GoCode.code_inst_rev_go_p k) :
    ∀ dd, (goPC V dm dd).Meets dd (Kraken.Labels.label! "inst_rev_go_p") := by
  intro dd
  induction dd using Nat.strongRecOn with
  | _ dd ih => exact goP_meets_below cal ih hk

end ConLecheX86.F2.Prove.Walk.GoP
