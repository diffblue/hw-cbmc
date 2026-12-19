// Ports of subroutines: old-style ports declared again as variables in the
// body (13.3), and `ref` arguments of subroutines with an automatic
// lifetime (13.5.2): explicitly, by the default lifetime of the module or
// package (6.21), and of class methods (8.6).
module m;
  function int f;
    input a;
    int a;
    f = a;
  endfunction
  task t;
    input [7:0] b;
    logic [7:0] b;
    $display(b);
  endtask
  function automatic void set(ref int x, input int v);
    x = v;
  endfunction
  task automatic swap(ref int x, ref int y);
    int z = x;
    x = y;
    y = z;
  endtask
  class C;
    int n;
    function void inc(ref int x); x++; endfunction
    static function int get(const ref int x); return x; endfunction
  endclass
endmodule
module automatic ma;
  function int g(const ref int x[4]);
    return x[0];
  endfunction
endmodule
package automatic p;
  task t(ref logic l); l = 1; endtask
endpackage
interface automatic i;
  function void clear(ref int q[$]); q.delete(); endfunction
endinterface
program automatic pr;
  task t(ref int x); x = 0; endtask
endprogram
