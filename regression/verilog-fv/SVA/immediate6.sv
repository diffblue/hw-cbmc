module main(input a);

  parameter P = 0;

  // The condition of the if statement is constant false,
  // hence the assertion is never executed and holds.
  always @(*)
    if(P)
      A0: assert(a);

  // Same, with the assertion in the else branch.
  always @(*)
    if(!P)
      ;
    else
      A1: assert(a);

  // The live branch must still be checked.
  always @(*)
    if(P)
      ;
    else
      A2: assert(a);

endmodule
