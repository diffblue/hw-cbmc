// Hierarchical references to the parameters of an instance created by a
// bind directive (23.11): outside of the instance only where no constant
// expression is required (a continuous assignment, procedural code, a
// bit-select of a variable, a delay, a function body), and inside of it
// also in a constant expression (`chk.W` in a module below the instance,
// an upward name by the module name, 23.8).  The constant uses outside are
// errors: tests/errors/bind_param_ref_*.sv.
module sub (); localparam int Z = chk.W; initial #1 $display("%m Z=%0d", Z); endmodule
module chk #(parameter int W = 4) (); sub s (); endmodule
module tgt (); endmodule
module top; tgt t ();
  logic [7:0] x = 8'h5a, y; int n = 0;
  assign y = t.c.W + 1;
  always_comb begin
    if (t.c.W == 6) n = 1;
    case (t.c.W) 6: n = 2; default: n = 3; endcase
  end
  initial begin
    #1 $display("y=%0d n=%0d x[W]=%0d x[W-:2]=%0d", y, n, x[t.c.W], x[t.c.W -: 2]);
    repeat (t.c.W) #1;
    #(t.c.W) $display("t=%0t", $time);
  end
  function int f(int a); return a + t.c.W; endfunction
  wire [31:0] z = f(1);
  initial #20 $display("z=%0d", z);
endmodule
bind tgt chk #(.W(6)) c ();
