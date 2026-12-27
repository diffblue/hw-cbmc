// Tagged unions (11.9) and pattern matching (12.6)
module tagged_test;
  typedef union tagged {
    void Invalid;
    int Valid;
  } VInt;

  typedef union tagged {
    struct {
      bit [4:0] reg1, reg2, regd;
    } Add;
    union tagged {
      bit [9:0] JmpU;
      struct {
        bit [1:0] cc;
        bit [9:0] addr;
      } JmpC;
    } Jmp;
  } Instr;

  VInt v;
  Instr instr;
  int rf [32];
  int n, pc;
  bit [3:0] nib;

  initial begin
    v = tagged Invalid;
    v = tagged Valid (42);
    v = tagged Valid 5;
    instr = tagged Add '{1, 2, 3};
    instr = tagged Jmp (tagged JmpU 10'd5);
    n = v.Valid;

    case (v) matches
      tagged Invalid : $display("invalid");
      tagged Valid .n : $display("valid %d", n);
    endcase

    case (instr) matches
      tagged Add '{.r1, .r2, .rd} &&& (rd != 0) : rf[rd] = rf[r1] + rf[r2];
      tagged Add '{.*, .*, 0} : ;
      tagged Jmp .j : case (j) matches
                        tagged JmpU .a : pc = pc + a;
                        tagged JmpC '{.c, .a} : if (rf[c] != 0) pc = a;
                      endcase
      default : ;
    endcase

    casez (instr) matches
      tagged Add '{5'b0000?, .*, .*} : ;
    endcase

    // named structure patterns, nested tagged patterns, filters
    if (instr matches (tagged Jmp (tagged JmpC '{cc:.c, addr:.a})))
      pc = a + c;
    else
      pc = 0;
    if (instr matches tagged Jmp .j &&& j matches tagged JmpC '{addr:.a})
      pc = a;
    if (instr matches tagged Jmp (tagged JmpC '{cc:.c, addr:.a}) &&& (rf[c] != 0))
      pc = a;
    // the pattern identifiers of different items and statements are
    // independent
    if (v matches tagged Valid .n) pc = n;

    // conditional expressions
    pc = v matches tagged Valid .x ? x : 0;
    nib = instr matches tagged Add '{4'b01zx, .r, .*} ? r[3:0] : 4'd2;
  end
endmodule
