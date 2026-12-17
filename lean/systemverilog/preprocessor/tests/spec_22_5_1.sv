// The examples of IEEE 1800-2023 22.5.1, with the documented expansions
// in the comments.  The examples that the standard calls illegal are in
// err_*.sv.  (The standard uses `TEST(FOO) for `MACRO4(FOO).)
`define wordsize 8
logic [1:`wordsize] data;
`define var_nand(dly) nand #dly
`var_nand(2) g121 (q21, n10, n11);
`var_nand(5) g122 (q22, n10, n11);
`define var_nand(dly)  nand  #dly // define a nand with variable delay
`var_nand(2) g121 (q21, n10, n11);
`define var_nand(dly)  nand       // define a nand with variable delay \
                                /* this is a block comment
                                   embedded in a multi-line macro */ \
                           #dly // this is the end of the macro definition
`var_nand(2) g121 (q21, n10, n11);
module main;
`define TEST """
many
many
more
lines""" // end of macro
initial $display(`TEST);
endmodule
`define D(x,y) initial $display("start", x , y, "end");
`D( "msg1" , "msg2" )
// expands to 'initial $display("start", "msg1" , "msg2", "end");'
`D( " msg1", )
// expands to 'initial $display("start", " msg1" , , "end");'
`D(, "msg2 ")
// expands to 'initial $display("start",  , "msg2 ", "end");'
`D(,)
// expands to 'initial $display("start",  , , "end");'
`D(  ,  )
// expands to 'initial $display("start",  , , "end");'
`define MACRO1(a=5,b="B",c) $display(a,,b,,c);
`MACRO1 ( , 2, 3 )  // argument a omitted, replaced by default
                    // expands to '$display(5,,2,,3);'
`MACRO1 ( 1 , , 3 ) // argument b omitted, replaced by default
                    // expands to '$display(1,,"B",,3);'
`MACRO1 ( , 2, )    // argument c omitted, replaced by nothing
                    // expands to '$display(5,,2,,);'
`define MACRO2(a=5, b, c="C") $display(a,,b,,c);
`MACRO2 (1, , 3)    // argument b omitted, replaced by nothing
                    // expands to '$display(1,,,,3);'
`MACRO2 (, 2, )     // a and c omitted, replaced by defaults
                    // expands to '$display(5,,2,,"C");'
`MACRO2 (, 2)       // a and c omitted, replaced by defaults
                    // expands to '$display(5,,2,,"C");'
`define \M@CRO3 (a=5, b=0, c="C") $display(a,,b,,c);
`\M@CRO3 ( 1 )       // b and c omitted, replaced by defaults
                    // expands to '$display(1,,0,,"C");'
`\M@CRO3 ( )         // all arguments replaced by defaults
                    // expands to '$display(5,,0,,"C");'
`define max(a,b)((a) > (b) ? (a) : (b))
n = `max(p+q, r+s);
// will expand as 'n = ((p+q) > (r+s) ? (p+q) : (r+s));'
`define TOP(a,b) a + b
`TOP( `TOP(b,1), `TOP(42,a) )
// expands to: b + 1 + 42 + a
module main;
`define HI Hello
`define LO "`HI, world"
`define H(x) "Hello, x"
initial begin
$display("`HI, world");
$display(`LO);
$display(`H(world));
end
endmodule
`define MACRO4(VAL) `"""line1\
line2 - VAL\
line3  backslash\\\
line4`""" // end of macro
$display(`MACRO4(FOO));
`define msg(x,y) `"x: `\`"y`\`"`"
$display(`msg(left side,right side));
// expands to '$display("left side: \"right side\"");'
`define append(f) f``_primary
`append(clock)
// expands to 'clock_primary'
`define home(filename) `"/home/mydir/filename`"
`home(myfile)
// as in `include `home(myfile): "/home/mydir/myfile"
`define EMPTY
`define DFLT(a=1) <a>
`DFLT(`EMPTY)
