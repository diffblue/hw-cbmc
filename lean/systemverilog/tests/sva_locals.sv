// Local variables of sequences and properties (16.10), sequence match
// items (16.11), expect (16.17), @sequence (9.4.2.4).
module sva_locals(input logic clk, input logic a, b, c, input logic [7:0] data_in,
                  input logic [7:0] data_out, input logic [7:0] pipe_in, pipe_out1,
                  input logic valid_in);
  localparam MAX = 5;

  property e;
    int x;
    (valid_in, x = pipe_in) |-> ##5 (pipe_out1 == (x + 1));
  endproperty

  sequence data_check;
    int x;
    a ##1 (!a, x = data_in) ##1 !b[*0:$] ##1 b && (data_out == x);
  endsequence

  property data_check_p;
    int x;
    a ##1 (!a, x = data_in) |=> !b[*0:$] ##1 b && (data_out == x);
  endproperty

  // accumulation in a repetition
  sequence rep_v;
    int x = 0;
    (a[->1], x += data_in)[*4] ##1 b ##1 c && (data_out == x);
  endsequence

  sequence count_a_cycles;
    int x;
    ($rose(a), x = 1) ##1 (a, x++)[*0:$] ##1 !a && (x <= MAX);
  endsequence

  // initializers in order (16.10)
  sequence inits;
    logic u, v = a, w = v || b;
    (c, u = w) ##1 u;
  endsequence

  // subroutine calls on a match (16.11)
  sequence s1;
    logic v, w;
    (a, v = c) ##1 (b[->1], w = c, $display("b after a with v = %h, w = %h", v, w));
  endsequence

  // a local variable passed to an untyped formal and assigned there (16.10)
  sequence sub_seq2(lv);
    (a ##1 !a, lv = data_in) ##1 !b[*0:$] ##1 b && (data_out == lv);
  endsequence

  sequence seq2;
    int v1;
    c ##1 sub_seq2(v1) ##1 (data_out == v1);
  endsequence

  // or: x flows out of both operands
  sequence s6;
    int x, y;
    ((a ##1 (b, x = data_in, y = data_out) ##1 c)
      or (c ##1 (1'b1, x = data_in) ##0 (data_out == x))) ##1 (x == pipe_in);
  endsequence

  // and: y is assigned in one operand only
  sequence s8;
    int x, y;
    ((a ##1 (b, x = data_in, y = data_out) ##1 c)
      and (c ##1 (1'b1, x = data_in) ##0 (data_out == x))) ##1 (y == pipe_in);
  endsequence

  sequence fm;
    int n;
    first_match(a ##[1:3] b, n = data_in) ##1 (data_out == n);
  endsequence

  a1: assert property (@(posedge clk) e);
  a2: assert property (@(posedge clk) data_check);
  a3: assert property (@(posedge clk) data_check_p);
  c1: cover property (@(posedge clk) rep_v);
  c2: cover property (@(posedge clk) count_a_cycles);
  c3: cover property (@(posedge clk) inits);
  c4: cover property (@(posedge clk) s1);
  c5: cover property (@(posedge clk) seq2);
  c6: cover property (@(posedge clk) s6);
  c7: cover property (@(posedge clk) s8);
  c8: cover property (@(posedge clk) fm);

  sequence abc;
    @(posedge clk) a ##1 b ##1 c;
  endsequence

  task automatic wait_for(input logic [7:0] value, output bit success);
    expect (@(posedge clk) ##[1:10] data_in == value) success = 1; else success = 0;
  endtask

  initial begin
    bit ok;
    @abc;
    @(abc) $display("abc again");
    expect (@(posedge clk) a ##1 b) else $error("expect failed");
    expect (@(posedge clk) a |=> c);
    wait_for(8'd23, ok);
  end
endmodule
