-- The scanner gives back two characters when a tick after an identifier
-- or a closing parenthesis is an attribute or qualified expression tick
-- rather than a character literal (IEEE 1076-2008 15.6); the columns of
-- the tokens that follow on the same line must not be affected. The
-- misplaced sign on line 8 is at column 45.
entity tick_column1 is port(a : in bit; o : out bit); end;
architecture rtl of tick_column1 is begin
  o <= bit'('1') and bit'(a) and (bit'(a) & -a);
end;
