// Comment edge cases (5.4): a block comment starts with /* and ends with
// the first */ after it; the * of the opening /* is not part of the
// closing */.  // and /* have no special meaning inside a block comment,
// and /* and */ none inside a // comment or a string literal.
module comments;
  /*/ not the end */ wire a;
  /*// a line comment inside a block comment
  wire not_declared;
  */ wire b;
  /* two stars **/ wire c;
  /***/ wire d;
  /*/*/ wire e;
  /* /* nested opening */ wire f;
  // /* a block comment inside a line comment
  wire g; // */
  initial $display("/* not a comment */ // nor this");
  wire h; /* multi
  line */ wire i;
`define M(x) x /*/ comment */
  wire `M(j);
  wire `M(/*/ k */ l);
`ifdef UNDEFINED
  /*/ `error in a skipped comment */
`endif
endmodule
