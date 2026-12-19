// break ends a randsequence (18.17.6), continue needs a loop (12.8)
module m;
  initial
    randsequence (main)
      main : { continue; };
    endsequence
endmodule
