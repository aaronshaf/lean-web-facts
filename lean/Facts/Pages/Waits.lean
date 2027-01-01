import Facts.Pages.ClickHost
import Facts.Pages.Compare
import Facts.Pages.DomHost

/-!
# The two pages that wait

What two scripts can be compared on: the page with a button, which is written by hand, and the one on lean-web's DOM.
-/

namespace Facts

/-- The page with a button in the engine of each browser. What its host keeps has no addresses in it. -/
def Click.pages : Pages where
  watch p hp := Click.watch p hp (Click.program p).plain rfl
  copies _ _ := { refs := fun _ => [], moved := fun _ _ => {}, rest := fun _ => 0, taken := fun _ => {} }

/-- Two scripts can stand for each other on the page with a button: in the engine of each browser and however often the visitor clicks they show the same,
in the same order, and no run of either ends because the model gives up. -/
def Click.Same (src out : Source) : Prop :=
  ∀ p ∈ Page.browsers, (Click.page p).Interchangeable ((Click.page p).start src) ((Click.page p).start out)

/-- spec 030 FR13: what the check says yes to can stand for the given script, however often the visitor clicks. -/
theorem Click.check_sound {src out : Source} (h : Pages.agrees (Click.pages.loadAll src) out = true) : Click.Same src out := Pages.agrees_sound h

/-- The page on lean-web's DOM in the engine of each browser. While it waits, what its host keeps has the address of the document in it and no other. -/
def Dom.pages : Pages where
  watch p hp := Dom.watch p hp (Dom.made p) rfl
  copies _ _ :=
    { refs := fun s => s.document.toList
      moved := fun f s => { s with document := s.document.map f, ledger := { s.ledger with effects := [], errors := [] } }
      rest := fun s => mixHash (mixHash (hash s.clock) (hash s.made)) (mixHash (hash s.ledger.causes) (hash s.ledger.current))
      taken := fun s => { s with ledger := { s.ledger with effects := [], errors := [] } } }

/-- Two scripts can stand for each other on this page: in the engine of each browser, whatever the visitor clicks and however often, the document looks the same and the same errors
are reported, and no run of either ends because the model gives up. -/
def Dom.Same (src out : Source) : Prop :=
  ∀ p ∈ Page.browsers, (Dom.scriptRun (Dom.made p)).Interchangeable ((Dom.scriptRun (Dom.made p)).start src) ((Dom.scriptRun (Dom.made p)).start out)

/-- spec 030 FR13: what the check says yes to can stand for the given script, whatever the visitor clicks and however often. -/
theorem Dom.check_sound {src out : Source} (h : Pages.agrees (Dom.pages.loadAll src) out = true) : Dom.Same src out := Pages.agrees_sound h

end Facts
