// A function whose arguments depend on random variables (1800-2023 18.5.11)
// is not supported in a constraint
module main;
  function automatic int f(int x); return x + 1; endfunction
  class C;
    rand int a;
    constraint c { f(a) == 3; }
  endclass
  C o;
  initial begin
    o = new;
    void'(o.randomize());
    $display("FAIL");
  end
endmodule
