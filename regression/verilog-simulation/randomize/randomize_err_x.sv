// x in a state variable of a constraint is an error (1800-2023 18.3)
module main;
  class C;
    rand int a;
    logic [7:0] n;
    constraint c { a < n; }
  endclass
  C o;
  initial begin
    o = new;
    void'(o.randomize());
    $display("FAIL");
  end
endmodule
