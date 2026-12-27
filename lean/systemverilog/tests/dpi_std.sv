// DPI imports and exports (35), named argument binding (13.5.4), the
// built-in std package (semaphore, mailbox, process; 15, 9.7), the
// built-in randomization methods (18.6-18.11) and class scope chains
package pkg;
  class Base #(type T = int);
    typedef T elem_t;
    static function int size(); return $bits(T); endfunction
  endclass
endpackage

module dpi_std;
  import "DPI-C" function int c_add(input int a, input int b);
  import "DPI-C" pure function real c_sqrt(real x);
  import "DPI-C" context task c_wait(int cycles);
  import "DPI-C" c_name = function void c_print(string s);
  import "DPI-C" function void c_fill(output int buf_ [4], input int n);
  export "DPI-C" function sv_add;
  export "DPI-C" sv_t = task sv_task;

  function int sv_add(int a, int b); return a + b; endfunction
  task sv_task; endtask

  function int f(int a, int b = 2, int c = 3); return a + b + c; endfunction

  class Packet;
    rand bit [7:0] addr;
    randc bit [3:0] tag;
    rand int len;
    constraint c_len { len < 64; }
    function void post_randomize(); endfunction
  endclass

  semaphore sem;
  mailbox #(int) mb;
  mailbox mb2;
  process p;
  Packet pk;
  int r, x, y;
  pkg::Base#(byte)::elem_t e;

  initial begin
    r = c_add(1, 2);
    r = f(1);
    r = f(.a(1), .c(5));
    r = f(1, .b(4));
    sem = new(1);
    sem.get(1);
    sem.put(1);
    r = sem.try_get();
    mb = new;
    mb.put(5);
    mb.get(x);
    r = mb.try_peek(y);
    r = mb.num();
    mb2 = new(4);
    p = process::self();
    if (p.status() == process::RUNNING) p.kill();
    pk = new;
    r = pk.randomize();
    r = pk.randomize() with { addr > 8'h10; len inside {[1:4]}; };
    r = pk.randomize(addr);
    pk.addr.rand_mode(0);
    pk.c_len.constraint_mode(0);
    r = pk.c_len.constraint_mode();
    pk.srandom(42);
    r = std::randomize(x, y) with { x < y; };
    r = pkg::Base#(byte)::size();
    e = 8'h1;
  end
endmodule
