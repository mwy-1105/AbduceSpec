// from x509-parser
// https://github.com/ANSSI-FR/x509-parser/blob/6f3bae3c52989180df6af46da1acb0329315b82a/src/x509-common.c#L7231-L7279

#include <stdint.h>
#include <unistd.h>

typedef uint8_t	  u8;
typedef uint16_t u16;
typedef uint32_t u32;
typedef uint64_t u64;

#define X509_FILE_NUM 0 /* See x509-utils.h for rationale */

/*
 * Historically, we used -__LINE__ as return value. This worked well when
 * the parser was a single file. Now that we have multiple files in the
 * project, we encode a unique numerical identifier for each file in the
 * return value. For that to work, we need each *implementation* file
 * to define a unique value for X509_FILE_NUM at its beginning.
 */
#define X509_FILE_LINE_NUM_ERR -1

/*
 * Max allowed buffer size for ASN.1 structures. Also note that
 * the type used for length in the whole code is an u32, so it
 * is pointless to set something higher than 2^32 - 1
 */
#define MAX_UINT32 (0xffffffffUL)
#define ASN1_MAX_BUFFER_SIZE (MAX_UINT32)


/*@
  @
requires \valid_read(b1 + (0 .. n-1));
requires \valid_read(b2 + (0 .. n-1));
requires n >= 0;
ensures \result == 0 <==> (\forall integer i; 0 <= i < n ==> b1[i] == b2[i]);
ensures \result == 1 <==> (\exists integer i; 0 <= i < n && b1[i] != b2[i]);
  @
assigns \nothing;
  @*/
int bufs_differ(const u8 *b1, const u8 *b2, u32 n)
{
	u32 i = 0;

	/*@
	loop invariant 0 <= i <= n;
	loop invariant (\forall integer k; 0 <= k < i ==> b1[k] == b2[k]);
	loop assigns i;
	loop variant n - i;
	  @*/
	for (i = 0; i < n; i++) {
		if(b1[i] != b2[i]) {
			return 1;
		}
	}

	return 0;
}

static const u8 null_encoded_val[] = { 0x05, 0x00 };


/*
 * Implements a function for parsing ASN1. NULL object. On success, the function
 * returns 0 and set 'parsed' parameters to the amount of bytes parsed (i.e. 2).
 * -1 is returned on error.
 */

/*@
requires len >= 0;
requires ((len > 0) && (buf != \null)) ==> \valid_read(buf + (0 .. (len - 1)));
requires (parsed != NULL) ==> \valid(parsed);
requires \separated(parsed, buf+(..));
  @
ensures ((len == 0) || (buf == NULL) || (parsed == NULL)) ==> \result == -X509_FILE_LINE_NUM_ERR;
ensures (len != 2) ==> \result == -X509_FILE_LINE_NUM_ERR;
ensures (len == 2 && len != 0 && buf != NULL && parsed != NULL) ==> (\result == 0 <==> (\forall integer i; 0 <= i < len ==> buf[i] == null_encoded_val[i]));
ensures (\result == 0) ==> *parsed == 2;
  @
assigns *parsed;
  @*/
int parse_null(const u8 *buf, u32 len, u32 *parsed)
{
	int ret;

	if ((len == 0) || (buf == NULL) || (parsed == NULL)) {
		ret = -X509_FILE_LINE_NUM_ERR;
		//ERROR_TRACE_APPEND(X509_FILE_LINE_NUM_ERR);
		goto out;
	}

	if (len != sizeof(null_encoded_val)) {
		ret = -X509_FILE_LINE_NUM_ERR;
		//ERROR_TRACE_APPEND(X509_FILE_LINE_NUM_ERR);
		goto out;
	}

	ret = bufs_differ(buf, null_encoded_val, sizeof(null_encoded_val));
	if (ret) {
		ret = -X509_FILE_LINE_NUM_ERR;
		//ERROR_TRACE_APPEND(X509_FILE_LINE_NUM_ERR);
		goto out;
	}

	ret = 0;
	*parsed = sizeof(null_encoded_val);

out:
	return ret;
}


/*
 * Handles expected lack of optinal parameters associated with sig and pubkey
 * OID. The function also support the case where lack of parames has been
 * implemented by some software by a adding a NULL instead of nothing.
 * We define specific sig and pubky function from that one below.
 */

/*@
	requires len >= 0;
	requires ((u64)off + (u64)len) <= MAX_UINT32;
	requires ((len > 0) && (cert != NULL)) ==> \valid_read(cert + (off .. (off + len - 1)));

	ensures (cert == NULL) ==> \result == -X509_FILE_LINE_NUM_ERR;
	ensures (cert != NULL && len == 0) ==> \result == 0;
	ensures (cert != NULL && len == 2 && cert + off == NULL) ==> \result == -X509_FILE_LINE_NUM_ERR;
	ensures (cert != NULL && len == 2 && cert + off != NULL) ==> (\result == 0 <==> (\forall integer i; 0 <= i < len ==> (cert + off)[i] == null_encoded_val[i]));
	ensures (cert != NULL && len != 0 && len != 2) ==> \result == -1;

	assigns \nothing;
*/
int parse_algoid_params_none(const u8 *cert, u32 off, u32 len)
{
	const u8 *buf = cert + off;
	u32 parsed = 0;
	int ret;

	if (cert == NULL) {
		ret = -X509_FILE_LINE_NUM_ERR;
		//ERROR_TRACE_APPEND(X509_FILE_LINE_NUM_ERR);
		goto out;
	}

	switch (len) {
		case 0: /* Nice ! */
			ret = 0;
			break;
		case 2: /* Null ? */
			ret = parse_null(buf, len, &parsed);
			if (ret) {
				//ERROR_TRACE_APPEND(X509_FILE_LINE_NUM_ERR);
			}
			break;
		default: /* Crap ! */
			ret = -1;
			//ERROR_TRACE_APPEND(X509_FILE_LINE_NUM_ERR);
			break;
	}

out:
	return ret;
}


int main() {
	u8 buf[2] = { 0x05, 0x00 };
	u32 len = 2;
	u32 off = 0;

	int ret = parse_algoid_params_none(buf, off, len);
	//@ assert ret == 0;

	return ret;
}