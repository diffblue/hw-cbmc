-- IEEE 1076-2008 9.1: & is an adding operator, and a sign may only
-- precede the first term of a simple expression
entity sign_after_concat1 is port(a : in bit_vector(1 downto 0); o : out bit_vector(2 downto 0)); end;
architecture rtl of sign_after_concat1 is
begin
  o <= a & -'1';
end;
