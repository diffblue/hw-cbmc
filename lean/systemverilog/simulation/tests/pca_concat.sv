// Procedural continuous assignments of concatenations (10.6): force of a
// concatenation of a part-select of a net and a variable follows its
// right-hand side and wins over procedural assignments; on release the net
// gets its driver back and the variable keeps its value (10.6.2); assign and
// deassign of a concatenation of variables (10.6.1); force over assign, and
// release restores the assign; nonblocking assignments to concatenations of
// selects, with an intra-assignment delay (10.4.2).
module tb;
  logic [3:0] a, b, p, r1, r2;
  wire [7:0] w;
  logic [7:0] q;
  logic [1:0] s;
  assign w = {a, b};
  initial begin
    a = 4'h1; b = 4'h2; p = 4'h9; r1 = 0; r2 = 0;
    #1 $display("1: %h %h %h", w, r1, r2);
    // a concatenation of a part-select of a net and a variable (10.6.2)
    force {w[7:4], r1} = {p, ~p};
    #1 $display("2: %h %h", w, r1);
    p = 4'h3; b = 4'h7;
    #1 $display("3: %h %h", w, r1);
    r1 = 4'h0;
    #1 $display("4: %h", r1);
    release {w[7:4], r1};
    #1 $display("5: %h %h", w, r1);
    r1 = 4'h4;
    #1 $display("6: %h", r1);
    // assign and deassign of a concatenation of variables (10.6.1)
    assign {r1, r2} = {p, p + 4'd1};
    #1 $display("7: %h %h", r1, r2);
    p = 4'ha;
    #1 $display("8: %h %h", r1, r2);
    r2 = 0;
    #1 $display("9: %h %h", r1, r2);
    // force overrides assign; release restores the assign (10.6.2)
    force r2 = 4'h0;
    #1 $display("10: %h %h", r1, r2);
    release r2;
    #1 $display("11: %h %h", r1, r2);
    deassign {r1, r2};
    p = 4'h5;
    #1 $display("12: %h %h", r1, r2);
    // nonblocking assignments to concatenations and selects
    s = 2'd1;
    {r1, q[s*4 +: 4]} <= {4'h6, 4'he};
    {r2[1:0], q[1:0]} <= 4'b1001;
    q[7] <= #2 1'b1;
    #1 $display("13: %h %h %h", r1, r2, q);
    #2 $display("14: %h", q);
  end
endmodule
