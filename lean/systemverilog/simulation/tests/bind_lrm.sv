// The examples of 23.11, made self-contained.
//
// `bind cpu fpu_props fpu_rules_1(a,b,c);` binds a program into every
// instance of the module cpu; the actuals a, b and c are those of cpu,
// not the variables a, b and c of `tb`, where the directive is written.
// The forms with a list of target instances (`cpu: cpu1` and `cpu: cpu1,
// cpu2, cpu3`) are the same directive with other instance names
// (fpu_rules_2, fpu_rules_3): the example uses fpu_rules_1 for all three,
// which would clash in one design (23.11, 3.13).  cpu4 is in none of the
// lists.
//
// `bind cr_unit range r1(c_clk,c_en,v_low,(in1&&in2));` binds an
// interface with an assertion into every instance of cr_unit, with an
// expression as an actual.
//
// `bind targetmod mycheck #(.param1(const4), .param2(8'h44))
// i_mycheck(.*, .p1(f1({v1, 1'b0, b1.c}, v2 & v3)), .p2(top.v4));`: the
// parameter values, the `.*` connections, a function call, a reference
// into an instance of targetmod and an absolute name are resolved in
// targetmod.
program fpu_props (input logic [3:0] x, y, z);
  initial #1 $display("%m: %0d %0d %0d", x, y, z);
endprogram

module cpu #(parameter int ID = 0) ();
  logic [3:0] a = ID, b = ID + 4'd1, c = ID + 4'd2;
endmodule

interface range (input clk, enable, input var int minval, expr);
  property crange_en;
    @(posedge clk) enable |-> (minval <= expr);
  endproperty
  range_chk: assert property (crange_en)
    else $display("%m.range_chk failed at %0t", $time);
endinterface

module cr_unit (input logic c_clk, input logic c_en, input int v_low, input logic in1, in2);
endmodule

module sub; logic c = 1'b1; endmodule

module mycheck #(parameter int param1 = 0, parameter logic [7:0] param2 = 0)
    (input logic [7:0] p1, input logic [7:0] p2, input logic clk, input logic [7:0] q);
  initial #1 $display("%m: param1=%0d param2=%h p1=%h p2=%h q=%h", param1, param2, p1, p2, q);
endmodule

module targetmod (input logic clk);
  localparam int const4 = 4;
  logic [7:0] q = 8'h0f;
  logic [2:0] v1 = 3'b101;
  logic [7:0] v2 = 8'hf0, v3 = 8'h3c;
  sub b1 ();
  function automatic logic [7:0] f1(logic [4:0] x, logic [7:0] y);
    return {3'b000, x} ^ y;
  endfunction
endmodule

module top;
  logic clk = 0;
  always #5 clk = ~clk;
  logic [7:0] v4 = 8'ha5;
  // the variables of the scope of the directives: not the actuals
  logic [3:0] a = 4'd9, b = 4'd9, c = 4'd9;
  cpu #(1) cpu1 ();
  cpu #(2) cpu2 ();
  cpu #(3) cpu3 ();
  cpu #(4) cpu4 ();
  bind cpu fpu_props fpu_rules_1(a,b,c);
  bind cpu: cpu1 fpu_props fpu_rules_2(a, b, c);
  bind cpu: cpu1, cpu2, cpu3 fpu_props fpu_rules_3(a, b, c);
  // range_chk fails at 15 (expr = in1 && in2 = 0 < v_low = 3) and at 25
  // (expr = 1 < 3), and holds from 35 on (v_low = 1); so the exit code is
  // 4 (a failed assertion)
  logic c_en = 0, in1 = 0, in2 = 1;
  int v_low = 3;
  initial begin
    #12 c_en = 1;
    #10 in1 = 1;
    #10 v_low = 1;
    #20 $finish;
  end
  cr_unit u_cr (clk, c_en, v_low, in1, in2);
  targetmod tm (clk);
endmodule

bind cr_unit range r1(c_clk,c_en,v_low,(in1&&in2));

bind targetmod
mycheck #(.param1(const4), .param2(8'h44))
i_mycheck(.*, .p1(f1({v1, 1'b0, b1.c}, v2 & v3)), .p2(top.v4));
