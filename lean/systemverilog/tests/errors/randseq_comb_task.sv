// 9.2.2.2.2: a task called from an always_comb procedure shall not block;
// a delay in a code block of a randsequence (18.17) blocks.
module top (input logic a, output int r);
  task automatic t(output int x);
    randsequence (main)
      main : first | second;
      first : { x = 1; };
      second : if (a) first else third;
      third : repeat (2) first | case (x) 0: first; default: last; endcase;
      last : { #1 x = 2; };
    endsequence
  endtask
  always_comb t(r);
endmodule
