/-
  The built-in package `std` (Clause 15, 9.7, 18.13, Annex G): the
  classes `semaphore`, `mailbox` and `process`, as SystemVerilog source
  that the front end parses ahead of the design (file `<std>`).  Its
  names are visible in every scope unless declared there (26.7); the
  package is not printed.  The bodies of `process` only make the methods type check;
  the simulator runs the bodies of `semaphore` and `mailbox`, and replaces
  those of `process` (`processCall` in `simulation/Exec.lean`).
-/

namespace SV

/-- The file name of the positions in the built-in package. -/
def stdFile : String := "<std>"

/-- The type names of the built-in package, known to the parser of the
design. -/
def stdTypeNames : List String := ["semaphore", "mailbox", "process"]

def stdPackageSource : String := "package std;
  // 15.3: the keys are an integer count; `get` waits (in the order in
  // which the processes started waiting) until enough keys are there
  class semaphore;
    local int keys;
    function new(int keyCount = 0); keys = keyCount; endfunction
    function void put(int keyCount = 1); keys = keys + keyCount; endfunction
    task get(int keyCount = 1);
      wait (keys >= keyCount);
      keys = keys - keyCount;
    endtask
    function int try_get(int keyCount = 1);
      if (keys >= keyCount) begin keys = keys - keyCount; return 1; end
      return 0;
    endfunction
  endclass

  // a mailbox without a parameter value is typeless (15.4); here its
  // messages are of type int.  A bound of 0 is unbounded.
  class mailbox #(type T = int);
    local T q[$];
    local int bound;
    function new(int bound = 0); this.bound = bound; endfunction
    function int num(); return q.size(); endfunction
    task put(T message);
      if (bound > 0) wait (q.size() < bound);
      q.push_back(message);
    endtask
    function int try_put(T message);
      if (bound > 0 && q.size() >= bound) return 0;
      q.push_back(message);
      return 1;
    endfunction
    task get(ref T message);
      wait (q.size() > 0);
      message = q.pop_front();
    endtask
    function int try_get(ref T message);
      if (q.size() == 0) return 0;
      message = q.pop_front();
      return 1;
    endfunction
    task peek(ref T message);
      wait (q.size() > 0);
      message = q[0];
    endtask
    function int try_peek(ref T message);
      if (q.size() == 0) return 0;
      message = q[0];
      return 1;
    endfunction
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
