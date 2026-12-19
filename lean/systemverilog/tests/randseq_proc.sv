// 9.2.2.2.2, 9.2.2.4, 18.17: the code blocks of the productions of a
// randsequence are part of the procedure: an always_ff procedure with a
// randsequence without event controls has one event control, and a task
// whose randsequence code blocks do not block can be called from
// always_comb.
module top (input logic clk, a, output logic [3:0] q, output int r);
  int n;
  task automatic t(output int x);
    x = 0;
    randsequence (main)
      main : first second third;
      first : { x = x + 1; };
      second : if (a) first else third;
      third : repeat (2) first | case (x) 0, 1: first; default: second; endcase;
    endsequence
  endtask
  always_comb t(r);
  always_ff @(posedge clk)
    randsequence ()
      s : { q <= q + 1; } | { q <= 0; };
    endsequence
endmodule
