// The messages of the severity tasks have the position, the time and the
// hierarchical name of the scope of the call (20.10): generate blocks,
// functions, nested named blocks, a named fork, a package task, a class
// method, and a labeled deferred assertion, whose default action is
// $error (16.3).
package pkg;
  task automatic pt; $info("pkg task"); endtask
endpackage
class C;
  function void m(); $info("method"); endfunction
endclass
module sub;
  function int f(); $warning("in function"); return 0; endfunction
  for (genvar i = 0; i < 2; i++) begin : g
    initial #1 $info("gen %0d", i);
  end
  initial begin : outer
    int x;
    begin : inner
      #2 x = f();
      $info("nested");
    end
    fork : fk
      $info("fork");
    join
    pkg::pt();
    begin
      C c = new;
      c.m();
    end
    lbl: assert #0 (0);
  end
endmodule
module top;
  sub u1();
endmodule
