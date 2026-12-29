// Covergroups embedded in parameterized and derived classes (19.4, 8.25).
class Base #(int W = 4);
  bit [W-1:0] v;
  covergroup cov;
    coverpoint v;                 // 2^W automatic bins
  endgroup
  function new();
    cov = new;
  endfunction
  function void put(bit [W-1:0] x);
    v = x;
    cov.sample();
  endfunction
endclass

class Derived extends Base #(2);
  function new();
    super.new();
  endfunction
endclass

module top;
  Base #(1) b1 = new;
  Derived d = new;
  Base b4 = new;
  initial begin
    b1.put(1);
    d.put(2); d.put(3);
    b4.put(9);
    // 1 of 2 bins, 2 of 4 bins, 1 of 16 bins
    $display("%0.2f %0.2f %0.2f", b1.cov.get_inst_coverage(), d.cov.get_inst_coverage(),
             b4.cov.get_inst_coverage());
  end
endmodule
