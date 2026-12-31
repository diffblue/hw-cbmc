// %m prints the hierarchical name of the subroutine or named block that
// calls the system task (1800-2017 21.2.1.6).
package p;
  function automatic void f;
    $display("f %m");
    begin : b
      $display("b %m");
    end
  endfunction

  class C;
    static function void s; $display("s %m"); endfunction
    function string g; return $sformatf("%m"); endfunction
    extern function void x;
    class N;
      static function void n; $display("n %m"); endfunction
    endclass
  endclass

  function void C::x; $display("x %m"); endfunction
endpackage

function string cu;
  $swrite(cu, "%m");
endfunction

module sub;
  task t;
    fork : fk
      $display("t %m");
    join
  endtask
endmodule

module main;
  import p::*;

  sub u();
  C c;

  if (1) begin : gen
    initial begin : ini
      #1 $display("gen %m");
      $strobe("strobe %m");
    end
  end

  initial begin
    $display("initial %m");
    f();
    C::s();
    C::N::n();
    c = new;
    $display("g %s", c.g());
    c.x();
    $display("cu %s", cu());
    u.t();
    begin : outer
      // an unnamed block is not a part of the name
      begin
        for (int i = 0; i < 1; i++) begin : inner
          $display("inner %m");
        end
      end
      $error("message %m");
    end
    $display("after %m");
  end
endmodule
