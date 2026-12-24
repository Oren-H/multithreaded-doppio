import ConLecheX86.Plain.F2.Prove.F1.PsLines2AppIe
import ConLecheX86.Plain.F2.Prove.F1.PsLines3Cuts
import ConLecheX86.Plain.F2.Prove.F1.PsLines2AppRd
import ConLecheX86.Plain.F2.Prove.F1.PsLines2AppLearn
import ConLecheX86.Plain.F2.Prove.F1.PsLines2AppEnd
import ConLecheX86.Plain.F2.Prove.F1.PsLines2AppOld
import ConLecheX86.Plain.F2.Prove.F1.PsLines2AppArg
import ConLecheX86.Plain.F2.Prove.F1.PsLines2AppFn
import ConLecheX86.Plain.F2.Prove.F1.PsLines2RunMade

open ConLecheX86 ConLecheX86.F2 ConLecheX86.F2.Prove ConLecheX86.F2.Prove.F1 ConLecheX86.F2.Prove.F1.PsLines2

namespace ConLecheX86.Plain

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open ConLecheX86.Model ConLecheX86.Model.Parse ConLecheX86.Prove.Store ConLecheX86.Prove.F1.Apply
open ConLecheX86.F2.Prove.Store ConLecheX86.F2.Prove.F1.Apply
open ConLecheX86.F2.Prove.F1.Lines (lineStep linesM)
open ConLecheX86.F2.Prove.F1.PsView
open ConLecheX86.Prove.F1.PsView (LineAt LinesAt nilBytes)
open ConLecheX86.Prove.F1.PsLines (off off_succ off_lt in_bytes Win win_cmp win_head win_join adr lineInv_in win_prefix win_ovl_ie
  win_lend win_app' bytesU_take_length nlf_bytesU nat_text lamPre lamPre_length_ie nat_in_line rd_at_off win_line)
open ConLecheX86.Prove.F1.Canon
open ConLeche.Frontend (ExprRec LineRec BinderInfoRec)
open ConLecheX86.Prove.F1.Swar

namespace ConLecheX86.F2.Prove.F1.PsLines2
open ConLecheX86.Prove ConLecheX86.Prove.F1

variable {V : Tables2} {W : RestView} [XHost]

theorem appIe_runs {k : Nat} (hk : XInfixAt code k) (LG : PState → BitVec 64 → BitVec 32 → BitVec 32 → Prop) (hLG : LGKeep LG)
    (room : Room) (dc : Nat) (hV : TablesKeep2 V) (x : LsArgs V (withTab W)) (R : SepProp) (ra : Int64) (t : MachineData) (j : Nat) (p : PState)
    (q : PImg V (withTab W)) {T : MachineState → Prop} (hgen : GenH LG room dc x R ra t j p q T) (hmk : AppMkH LG room dc x R ra t j p q T)
    (hold : OldH LG room dc x R ra t j p q T) (hrun : RunMadeH LG room dc x R ra t j p q T) : IeH LG room dc x R ra t j p q T := by
  intro g P a f s hF hP ha hf hsi hdi hdx hm
  have hR : ∀ i, (aicuts LG room dc x R ra t j p q).Region (fun st => Runs st.pc st.data T) i := fun
    | .ie g P a f => ai_ie hk LG room dc x R ra t j p q hold hrun hV hLG g P a f
    | .cnt g c P a f n => ai_cnt hk LG room dc x R ra t j p q g c P a f n
    | .fin g P a f n => ai_fin hk LG room dc x R ra t j p q hgen hmk g P a f n
    | .ieread g P a f => ai_ieread hk LG room dc x R ra t j p q hgen g P a f
    | .ierdv g P a f => ai_ierdv hk LG room dc x R ra t j p q hgen g P a f
    | .dead g a f => ai_dead hk LG room dc x R ra t j p q g a f
    | .learnt g a f => ai_learnt hk LG room dc x R ra t j p q hmk g a f
  exact runs_trans ((aicuts LG room dc x R ra t j p q).runs_label hR (.ie g P a f) rfl ⟨hF, hP, ha, hf, hsi, hdi, hdx⟩ hm) fun _ h => h

/-- The first form at `ps_plain__fnread`, as the loop enters it. -/
theorem fnread_runs {k : Nat} (hk : XInfixAt code k) (LG : PState → BitVec 64 → BitVec 32 → BitVec 32 → Prop)
    (room : Room) (dc : Nat) (x : LsArgs V (withTab W)) (R : SepProp) (ra : Int64) (t : MachineData) (j : Nat) (p : PState)
    (q : PImg V (withTab W)) {T : MachineState → Prop} (hgen : GenH LG room dc x R ra t j p q T) (hie : IeH LG room dc x R ra t j p q T)
    (hredo : RedoH LG room dc x R ra t j p q T) : FnreadH LG room dc x R ra t j T p q := by
  intro g P a s hF hax hm
  have hR : ∀ i, (afcuts false LG room dc x R ra t j p q g).Region (fun st => Runs st.pc st.data T) i := fun
    | .fn P a => af_fn hk false LG room dc x R ra t j p q g hie P a
    | .fnread P a => af_fnread hk false LG room dc x R ra t j p q g (fun _ => hredo) P a
    | .fnnum P a => af_fnnum hk false LG room dc x R ra t j p q g hgen P a
    | .frdv P a => af_frdv hk false LG room dc x R ra t j p q g hgen hie P a
  exact runs_trans ((afcuts false LG room dc x R ra t j p q g).runs_label hR (.fnread P a) rfl ⟨hF, hax⟩ hm) fun _ h => h

/-- **One application line by the first form**: from its head, from behind its argument, from behind its function; a line made in place hands the next one
to the loop (`ReH`). -/
theorem appLine_runs {k : Nat} (hk : XInfixAt code k) (LG : PState → BitVec 64 → BitVec 32 → BitVec 32 → Prop) (hLG : LGKeep LG)
    (room : Room) (dc : Nat) (hV : TablesKeep2 V) (hmk : ConLecheX86.F2.Prove.Store.MkApp.mkAppRC.Meets dc (Kraken.Labels.label! "st_mk_app"))
    (x : LsArgs V (withTab W)) (R : SepProp) (ra : Int64) (t : MachineData) {T : MachineState → Prop} (j : Nat) (p : PState) (q : PImg V (withTab W))
    (hg : GenH LG room dc x R ra t j p q T) (hE : GiveH R t T) (hmade : MadeH LG room dc x R ra t j p q T)
    (hcarry : ∀ p' q', CarryH LG room dc x R ra t (j + 1) p' q' T) (hre : ∀ p' q', ReH LG room dc x R ra t (j + 1) p' q' T) :
    OnH LG room dc x R ra t j p q T ∧ FnreadH LG room dc x R ra t j T p q ∧ IeH LG room dc x R ra t j p q T ∧ AppMkH LG room dc x R ra t j p q T := by
  have hrun := runMade_runs hk LG room dc x R ra t j p q hre hcarry
  have hold := old_runs hk LG hLG room dc hV x R ra t j p q hrun
  have hend := appMk_runs hk LG hLG room dc hV hmk x R ra t j p q hE hmade
  have hie := appIe_runs hk LG hLG room dc hV x R ra t j p q hg hend hold hrun
  have hfn1 := fn_runs_k hk LG room dc x R ra t j p q hg hie
  have hredo := redo_runs hk LG room dc x R ra t j p q hg hfn1
  exact ⟨arg_runs hk LG room dc x R ra t j p q hg (fn_runs hk LG room dc x R ra t j p q hg hie hredo) hfn1,
    fnread_runs hk LG room dc x R ra t j p q hg hie hredo, hie, hend⟩

end ConLecheX86.F2.Prove.F1.PsLines2

end ConLecheX86.Plain
