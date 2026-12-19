/-
  The built-in package `std` (Clause 15, 9.7, 18.13, Annex G): the
  classes `semaphore`, `mailbox` and `process`, as SystemVerilog source
  that the front end parses ahead of the design (file `<std>`).  Its
  names are visible in every scope unless declared there (26.7); the
  package is not printed.  The bodies only make the methods type check;
  the simulator does not run them (classes are unsupported there).
-/

namespace SV

/-- The file name of the positions in the built-in package. -/
def stdFile : String := "<std>"

/-- The type names of the built-in package, known to the parser of the
design. -/
def stdTypeNames : List String := ["semaphore", "mailbox", "process"]

def stdPackageSource : String := "package std;
  class semaphore;
    function new(int keyCount = 0); endfunction
    function void put(int keyCount = 1); endfunction
    task get(int keyCount = 1); endtask
    function int try_get(int keyCount = 1); return 0; endfunction
  endclass

  // a mailbox without a parameter value is typeless (15.4); here its
  // messages are of type int
  class mailbox #(type T = int);
    function new(int bound = 0); endfunction
    function int num(); return 0; endfunction
    task put(T message); endtask
    function int try_put(T message); return 0; endfunction
    task get(ref T message); endtask
    function int try_get(ref T message); return 0; endfunction
    task peek(ref T message); endtask
    function int try_peek(ref T message); return 0; endfunction
  endclass

  class process;
    typedef enum { FINISHED, RUNNING, WAITING, SUSPENDED, KILLED } state;
    static function process self(); return null; endfunction
    function state status(); return FINISHED; endfunction
    function void kill(); endfunction
    task await(); endtask
    function void suspend(); endfunction
    function void resume(); endfunction
    function void srandom(int seed); endfunction
    function string get_randstate(); return \"\"; endfunction
    function void set_randstate(string state); endfunction
  endclass
endpackage
"

end SV
